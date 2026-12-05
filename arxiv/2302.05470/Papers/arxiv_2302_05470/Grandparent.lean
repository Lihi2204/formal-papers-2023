module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agniv Sarkar, Eric Severson, "Properties of
   k-Descending Trees", arXiv:2302.05470 (v1), https://arxiv.org/abs/2302.05470v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05470.Defs
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Grandparent Theorem and Child-Count Indicator Graphs

This module formalizes Section 4 (`def:cci-graph`, `lem:a-b`, `thm:grand`) of Sarkar and Severson
(`arXiv:2302.05470v1`) for quadratic growth parameters $k = \frac{a + \sqrt{a^2 + 4b}}{2}$
satisfying $k = a + b/k$, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_05470.quadRoot`, `quadConj`: the quadratic root
  $k = \frac{a + \sqrt{a^2 + 4b}}{2}$ and its algebraic conjugate, together with bounds,
  floor/ceiling/fractional-part formulas, and irrationality (`quadRoot_irrational`).
- `Papers.arxiv_2302_05470.activeChildCount`, `activeChildIndices`, `quadCciFun`, `ithChild`,
  `childCount_eq_activeChildCount_of_ne_zero`, `childCount_eq_activeChildCount_quad`:
  the child-count indicator graph (`def:cci-graph`).
- `Papers.arxiv_2302_05470.child_countIndicator_eq` (`lem:a-b`): the algebraic formula
  $\{c_i \cdot k\} = \{(i - \{n \cdot k\}) \cdot b/k\}$ for the $i$th child of $n \ge 1$.
- `Papers.arxiv_2302_05470.grandparent_pos` (on $[0, 1) \setminus \{1 - \{k\}\}$),
  `grandparent_neg` (on $[0, 1)$), `grandparent_pos_node`, `grandparent_neg_node`: sharp versions
  of the grandparent theorem (`thm:grand`) and their node-level corollaries.
- `Papers.arxiv_2302_05470.errata_grand_*`: compiling counterexamples documenting boundary
  exceptions to the unguarded statement of `thm:grand` in `arXiv:2302.05470v1`.
-/

public section

namespace Papers.arxiv_2302_05470

/-! ### Quadratic Family $k = (a + \sqrt{a^2 + 4b}) / 2$ -/

/-- Larger quadratic root $k = (a + \sqrt{a^2 + 4b}) / 2$ solving $k^2 = ak + b$. -/
noncomputable def quadRoot (a b : ℤ) : ℝ :=
  ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2

theorem quadRoot_def (a b : ℤ) :
    quadRoot a b = ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2 := by
  rfl

/-- Conjugate quadratic root $(a - \sqrt{a^2 + 4b}) / 2$ solving $k^2 = ak + b$. -/
noncomputable def quadConj (a b : ℤ) : ℝ :=
  ((a : ℝ) - Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2

theorem quadConj_def (a b : ℤ) :
    quadConj a b = ((a : ℝ) - Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))) / 2 := by
  rfl

private lemma quadDisc_nonneg {a b : ℤ} (hb_lo : 1 - a ≤ b) :
    0 ≤ (a : ℝ) ^ 2 + 4 * (b : ℝ) := by
  have h : (1 : ℝ) - (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_lo
  nlinarith [sq_nonneg ((a : ℝ) - 2)]

theorem quadDisc_pos {a b : ℤ} (hb_lo : 1 - a < b) :
    0 < (a : ℝ) ^ 2 + 4 * (b : ℝ) := by
  have h : (1 : ℝ) - (a : ℝ) < (b : ℝ) := by exact_mod_cast hb_lo
  nlinarith [sq_nonneg ((a : ℝ) - 2)]

theorem quadRoot_gt_one {a b : ℤ} (hb_lo : 1 - a < b) : 1 < quadRoot a b := by
  rw [quadRoot_def]
  have h : (1 : ℝ) - (a : ℝ) < (b : ℝ) := by exact_mod_cast hb_lo
  have hlt : 2 - (a : ℝ) < Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) := by
    rcases lt_or_ge (2 - (a : ℝ)) 0 with hneg | hnn
    · exact hneg.trans_le (Real.sqrt_nonneg _)
    · rw [Real.lt_sqrt hnn]; nlinarith
  linarith

theorem quadRoot_sq {a b : ℤ} (hb_lo : 1 - a ≤ b) :
    (quadRoot a b) ^ 2 = (a : ℝ) * quadRoot a b + (b : ℝ) := by
  rw [quadRoot_def]
  set s := Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))
  have hsq : s ^ 2 = (a : ℝ) ^ 2 + 4 * (b : ℝ) := Real.sq_sqrt (quadDisc_nonneg hb_lo)
  calc (((a : ℝ) + s) / 2) ^ 2 = ((a : ℝ) ^ 2 + 2 * (a : ℝ) * s + s ^ 2) / 4 := by ring
    _ = (a : ℝ) * (((a : ℝ) + s) / 2) + (b : ℝ) := by rw [hsq]; ring

theorem quadConj_sq {a b : ℤ} (hb_lo : 1 - a ≤ b) :
    (quadConj a b) ^ 2 = (a : ℝ) * quadConj a b + (b : ℝ) := by
  rw [quadConj_def]
  set s := Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))
  have hsq : s ^ 2 = (a : ℝ) ^ 2 + 4 * (b : ℝ) := Real.sq_sqrt (quadDisc_nonneg hb_lo)
  calc (((a : ℝ) - s) / 2) ^ 2 = ((a : ℝ) ^ 2 - 2 * (a : ℝ) * s + s ^ 2) / 4 := by ring
    _ = (a : ℝ) * (((a : ℝ) - s) / 2) + (b : ℝ) := by rw [hsq]; ring

theorem quadRoot_eq_add_div {a b : ℤ} (hb_lo : 1 - a < b) :
    quadRoot a b = (a : ℝ) + (b : ℝ) / quadRoot a b := by
  have hk_pos : 0 < quadRoot a b := zero_lt_one.trans (quadRoot_gt_one hb_lo)
  have hsq := quadRoot_sq hb_lo.le
  field_simp [hk_pos.ne']; linarith

theorem quadRoot_add_quadConj (a b : ℤ) : quadRoot a b + quadConj a b = (a : ℝ) := by
  rw [quadRoot_def, quadConj_def]; ring

theorem quadRoot_mul_quadConj {a b : ℤ} (hb_lo : 1 - a ≤ b) :
    quadRoot a b * quadConj a b = -(b : ℝ) := by
  rw [quadRoot_def, quadConj_def]
  set s := Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ))
  have hsq : s ^ 2 = (a : ℝ) ^ 2 + 4 * (b : ℝ) := Real.sq_sqrt (quadDisc_nonneg hb_lo)
  calc (((a : ℝ) + s) / 2) * (((a : ℝ) - s) / 2) = ((a : ℝ) ^ 2 - s ^ 2) / 4 := by ring
    _ = -(b : ℝ) := by rw [hsq]; ring

theorem quadRoot_sub_quadConj (a b : ℤ) :
    quadRoot a b - quadConj a b = Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) := by
  rw [quadRoot_def, quadConj_def]; ring

theorem abs_quadConj_lt_one {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b) (hb_hi : b < 1 + a) :
    |quadConj a b| < 1 := by
  rw [abs_lt, quadConj_def]
  have ha_real : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hlo : (1 : ℝ) - (a : ℝ) < (b : ℝ) := by exact_mod_cast hb_lo
  have hhi : (b : ℝ) < 1 + (a : ℝ) := by exact_mod_cast hb_hi
  have hsqrt_lt : Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) < (a : ℝ) + 2 := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  have hlt_sqrt : (a : ℝ) - 2 < Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) := by
    rcases lt_or_ge ((a : ℝ) - 2) 0 with hneg | hnn
    · exact hneg.trans_le (Real.sqrt_nonneg _)
    · rw [Real.lt_sqrt hnn]; nlinarith
  constructor <;> linarith

theorem quadRoot_bounds_pos {a b : ℤ} (hb : 0 < b) (hb_hi : b < 1 + a) :
    (a : ℝ) < quadRoot a b ∧ quadRoot a b < (a : ℝ) + 1 := by
  rw [quadRoot_def]
  have hb_real : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hhi : (b : ℝ) < 1 + (a : ℝ) := by exact_mod_cast hb_hi
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 0 ≤ a)
  have h1 : (a : ℝ) < Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) := by
    rw [Real.lt_sqrt ha_nn]; nlinarith
  have h2 : Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) < (a : ℝ) + 2 := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  constructor <;> linarith

theorem quadRoot_bounds_neg {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b) (hb : b < 0) :
    (a : ℝ) - 1 < quadRoot a b ∧ quadRoot a b < (a : ℝ) := by
  rw [quadRoot_def]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hlo : (1 : ℝ) - (a : ℝ) < (b : ℝ) := by exact_mod_cast hb_lo
  have hb_neg : (b : ℝ) < 0 := by exact_mod_cast hb
  have h1 : (a : ℝ) - 2 < Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) := by
    rcases lt_or_ge ((a : ℝ) - 2) 0 with hneg | hnn
    · exact hneg.trans_le (Real.sqrt_nonneg _)
    · rw [Real.lt_sqrt hnn]; nlinarith
  have h2 : Real.sqrt ((a : ℝ) ^ 2 + 4 * (b : ℝ)) < (a : ℝ) := by
    rw [Real.sqrt_lt' ha_pos]; nlinarith
  constructor <;> linarith

theorem quadRoot_zero {a b : ℤ} (ha : 0 ≤ a) (hb : b = 0) : quadRoot a b = (a : ℝ) := by
  subst hb; rw [quadRoot_def]
  simp only [Int.cast_zero, mul_zero, add_zero, Real.sqrt_sq (by exact_mod_cast ha : (0 : ℝ) ≤ a)]
  ring

theorem floor_quadRoot_pos {a b : ℤ} (hb : 0 < b) (hb_hi : b < 1 + a) :
    ⌊quadRoot a b⌋₊ = a.toNat := by
  obtain ⟨hlo, hhi⟩ := quadRoot_bounds_pos hb hb_hi
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 0 ≤ a)
  have ha_cast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ a)
  rw [Nat.floor_eq_iff (by linarith), ha_cast]; exact ⟨hlo.le, hhi⟩

theorem ceil_quadRoot_pos {a b : ℤ} (hb : 0 < b) (hb_hi : b < 1 + a) :
    ⌈quadRoot a b⌉₊ = a.toNat + 1 := by
  obtain ⟨hlo, hhi⟩ := quadRoot_bounds_pos hb hb_hi
  have ha_cast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ a)
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]; push_cast; rw [ha_cast]; exact ⟨hlo, hhi.le⟩

theorem fract_quadRoot_pos {a b : ℤ} (hb : 0 < b) (hb_hi : b < 1 + a) :
    Int.fract (quadRoot a b) = (b : ℝ) / quadRoot a b := by
  obtain ⟨hlo, hhi⟩ := quadRoot_bounds_pos hb hb_hi
  rw [Int.fract, Int.floor_eq_iff.mpr ⟨hlo.le, hhi⟩]
  conv_lhs => rw [quadRoot_eq_add_div (by omega)]
  ring

theorem floor_quadRoot_neg {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b) (hb : b < 0) :
    ⌊quadRoot a b⌋₊ = a.toNat - 1 := by
  obtain ⟨hlo, hhi⟩ := quadRoot_bounds_neg ha hb_lo hb
  have ha_cast : (((a.toNat - 1 : ℕ) : ℝ)) = (a : ℝ) - 1 := by
    rw [show (a.toNat - 1 : ℕ) = (a - 1).toNat by omega]
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ a - 1)
  have h1 : (1 : ℝ) ≤ (a : ℝ) - 1 := by exact_mod_cast (by omega : 1 ≤ a - 1)
  rw [Nat.floor_eq_iff (by linarith), ha_cast]; exact ⟨hlo.le, by linarith⟩

theorem ceil_quadRoot_neg {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b) (hb : b < 0) :
    ⌈quadRoot a b⌉₊ = a.toNat := by
  obtain ⟨hlo, hhi⟩ := quadRoot_bounds_neg ha hb_lo hb
  have ha_pos : a.toNat ≠ 0 := by omega
  have ha_cast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ a)
  rw [Nat.ceil_eq_iff ha_pos, Nat.cast_pred (Nat.pos_of_ne_zero ha_pos), ha_cast]
  exact ⟨hlo, hhi.le⟩

theorem one_sub_fract_quadRoot_neg {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b) (hb : b < 0) :
    1 - Int.fract (quadRoot a b) = -(b : ℝ) / quadRoot a b := by
  obtain ⟨hlo, hhi⟩ := quadRoot_bounds_neg ha hb_lo hb
  have hfl : ⌊quadRoot a b⌋ = a - 1 := by
    rw [Int.floor_eq_iff]; push_cast; exact ⟨hlo.le, by linarith⟩
  rw [Int.fract, hfl]; conv_lhs => rw [quadRoot_eq_add_div hb_lo]
  push_cast; ring

theorem irrational_of_sq_eq_int_add {k : ℝ} {a b : ℤ}
    (hk_sq : k ^ 2 = (a : ℝ) * k + (b : ℝ)) (hk_not_int : ∀ m : ℤ, k ≠ m) :
    Irrational k := by
  rintro ⟨⟨N, D, hD0, hcop⟩, hq⟩
  have hD_ne : ((D : ℤ) : ℝ) ≠ 0 := by rw [Int.cast_ne_zero, Int.natCast_ne_zero]; exact hD0
  have hq' : k = (N : ℝ) / ((D : ℤ) : ℝ) := by rw [← hq, Rat.mk_eq_divInt, Rat.cast_divInt]
  rw [hq'] at hk_sq; field_simp [hD_ne] at hk_sq
  have hdvd : (D : ℤ) ∣ N ^ 2 := ⟨N * a + D * b, by exact_mod_cast hk_sq⟩
  rw [← Int.dvd_natAbs, Int.natAbs_pow, Int.natCast_dvd_natCast] at hdvd
  have hD1 : D = 1 := by
    simpa [Nat.gcd_eq_left hdvd] using (hcop.symm.pow_right 2).gcd_eq_one
  subst hD1; apply hk_not_int N; rw [hq']; simp

theorem quadRoot_irrational {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b) (hb_hi : b < 1 + a)
    (hb_ne : b ≠ 0) : Irrational (quadRoot a b) := by
  refine irrational_of_sq_eq_int_add (quadRoot_sq hb_lo.le) (fun m hm ↦ ?_)
  rcases lt_or_gt_of_ne hb_ne with hneg | hpos
  · obtain ⟨hlo, hhi⟩ := quadRoot_bounds_neg ha hb_lo hneg
    rw [hm] at hlo hhi
    have h1 : a - 1 < m := by exact_mod_cast hlo
    have h2 : m < a := by exact_mod_cast hhi
    omega
  · obtain ⟨hlo, hhi⟩ := quadRoot_bounds_pos hpos hb_hi
    rw [hm] at hlo hhi
    have h1 : a < m := by exact_mod_cast hlo
    have h2 : m < a + 1 := by exact_mod_cast hhi
    omega

/-! ### Child-Count Indicator Graph (`def:cci-graph`) and `lem:a-b` -/

/-- Active child count at indicator coordinate $x$ in the child-count indicator graph:
equal to $\lceil k \rceil$ on `cciCeilRange k` (or whenever $\lfloor k \rfloor = \lceil k \rceil$)
and $\lfloor k \rfloor$ otherwise. -/
noncomputable def activeChildCount (k x : ℝ) : ℕ :=
  @ite ℕ (x ∈ cciCeilRange k) (Classical.propDecidable _) ⌈k⌉₊ ⌊k⌋₊

theorem activeChildCount_def (k x : ℝ) :
    activeChildCount k x =
      @ite ℕ (x ∈ cciCeilRange k) (Classical.propDecidable _) ⌈k⌉₊ ⌊k⌋₊ := by
  rfl

theorem childCount_eq_activeChildCount_of_ne_zero {k : ℝ} (hk : 1 < k) {n : ℕ}
    (h : ⌊k⌋₊ = ⌈k⌉₊ ∨ countIndicator k n ≠ 0) :
    childCount k n = activeChildCount k (countIndicator k n) := by
  classical
  have hcc := childCount_eq_floor_or_ceil hk n
  rcases h with heq | hne0
  · by_cases hfl : countIndicator k n ∈ floorRange k
    · rw [hcc.1 hfl, activeChildCount_def, heq]; split_ifs <;> rfl
    · rw [hcc.2 hfl, activeChildCount_def, heq]; split_ifs <;> rfl
  · have hpos : 0 < countIndicator k n :=
      lt_of_le_of_ne (countIndicator_nonneg k n) hne0.symm
    have hlt1 : countIndicator k n < 1 := countIndicator_lt_one k n
    rw [activeChildCount_def]
    split_ifs with hcci
    · rw [mem_cciCeilRange_iff] at hcci
      exact hcc.2 fun hfl ↦ by rw [mem_floorRange_iff] at hfl; linarith [hcci.1, hfl.2]
    · rw [mem_cciCeilRange_iff, not_and_or, not_lt] at hcci
      exact hcc.1 (by
        rw [mem_floorRange_iff]; exact ⟨hpos, hcci.resolve_right (not_not.mpr hlt1.le)⟩)

theorem childCount_eq_activeChildCount_quad {k : ℝ} (hk : 1 < k) {a b : ℤ}
    (hk_eq : k = (a : ℝ) + (b : ℝ) / k) {n : ℕ} (hn : 0 < n) :
    childCount k n = activeChildCount k (countIndicator k n) := by
  refine childCount_eq_activeChildCount_of_ne_zero hk ?_
  by_cases h_int : ∃ m : ℤ, k = (m : ℝ)
  · obtain ⟨m, rfl⟩ := h_int
    have hm1 : 1 < m := by exact_mod_cast hk
    have hm_cast : (m : ℝ) = ((m.toNat : ℕ) : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ m)).symm
    rw [hm_cast, Nat.floor_natCast, Nat.ceil_natCast]
    exact Or.inl rfl
  · push Not at h_int
    have hk_ne : k ≠ 0 := (zero_lt_one.trans hk).ne'
    have hk_sq : k ^ 2 = (a : ℝ) * k + (b : ℝ) := by
      calc k ^ 2 = k * ((a : ℝ) + (b : ℝ) / k) := by rw [sq]; conv_rhs => rw [← hk_eq]
        _ = (a : ℝ) * k + (b : ℝ) := by field_simp [hk_ne]
    have hk_irr : Irrational k := irrational_of_sq_eq_int_add hk_sq h_int
    refine Or.inr fun h0 ↦ ?_
    rw [countIndicator_def] at h0
    exact (hk_irr.natCast_mul hn.ne').ne_int ⌊(n : ℝ) * k⌋
      (by linarith [Int.floor_add_fract ((n : ℝ) * k)])

/-- Active child indices $\{1, \dots, \mathrm{activeChildCount}(k, x)\}$ at $x$. -/
noncomputable def activeChildIndices (k x : ℝ) : Finset ℕ :=
  Finset.Icc 1 (activeChildCount k x)

theorem activeChildIndices_def (k x : ℝ) :
    activeChildIndices k x = Finset.Icc 1 (activeChildCount k x) := by
  rfl

@[simp]
theorem mem_activeChildIndices_iff (k x : ℝ) (i : ℕ) :
    i ∈ activeChildIndices k x ↔ 1 ≤ i ∧ i ≤ activeChildCount k x := by
  rw [activeChildIndices_def, Finset.mem_Icc]

/-- The $i$th branch of the child-count indicator graph for $k = a + b/k$:
$f_i(x) = \{(i - x) \cdot (b / k)\}$. -/
noncomputable def quadCciFun (k : ℝ) (b : ℤ) (i : ℕ) (x : ℝ) : ℝ :=
  Int.fract (((i : ℝ) - x) * ((b : ℝ) / k))

theorem quadCciFun_def (k : ℝ) (b : ℤ) (i : ℕ) (x : ℝ) :
    quadCciFun k b i x = Int.fract (((i : ℝ) - x) * ((b : ℝ) / k)) := by
  rfl

/-- The $i$th smallest child ($1$-indexed) of node $n$ in the $k$-descending tree:
$c_i = \lceil n \cdot k \rceil + i - 1$. -/
noncomputable def ithChild (k : ℝ) (n i : ℕ) : ℕ :=
  ⌈(n : ℝ) * k⌉₊ + i - 1

theorem ithChild_def (k : ℝ) (n i : ℕ) : ithChild k n i = ⌈(n : ℝ) * k⌉₊ + i - 1 := by
  rfl

theorem children_eq_image_ithChild {k : ℝ} (hk : 1 < k) (n : ℕ) :
    children k n = (Finset.Icc 1 (childCount k n)).image (ithChild k n) := by
  ext c
  rw [children_def, Finset.mem_Ico, Finset.mem_image]
  have hcc := childCount_eq_ceil_sub_ceil k n
  have hpos := childCount_pos hk n
  constructor
  · rintro ⟨hc1, hc2⟩
    refine ⟨c - ⌈(n : ℝ) * k⌉₊ + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [ithChild_def]; omega
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi; rw [ithChild_def]; omega

/-- If $k > 1$ satisfies $k = a + b/k$ ($a, b \in \mathbb{Z}$), then for every $n \ge 1$ and
$i \ge 1$, the $i$th child $c_i = \lceil n k \rceil + i - 1$ has count indicator
$\{c_i k\} = \{(i - \{n k\}) \cdot (b / k)\}$. -/
theorem child_countIndicator_eq {k : ℝ} (hk : 1 < k) {a b : ℤ}
    (hk_eq : k = (a : ℝ) + (b : ℝ) / k) {n : ℕ} (hn : 0 < n)
    {i : ℕ} (hi1 : 1 ≤ i) :
    countIndicator k (⌈(n : ℝ) * k⌉₊ + i - 1) = quadCciFun k b i (countIndicator k n) := by
  have hk_ne : k ≠ 0 := (zero_lt_one.trans hk).ne'
  rw [countIndicator_def, quadCciFun_def, countIndicator_def]
  by_cases h_int : ∃ m : ℤ, k = (m : ℝ)
  · obtain ⟨m, rfl⟩ := h_int
    have hbk : (b : ℝ) / (m : ℝ) = ((m - a : ℤ) : ℝ) := by push_cast; linarith
    have hlhs : Int.fract (((⌈(n : ℝ) * (m : ℝ)⌉₊ + i - 1 : ℕ) : ℝ) * (m : ℝ)) = 0 := by
      rw [show ((⌈(n : ℝ) * (m : ℝ)⌉₊ + i - 1 : ℕ) : ℝ) * (m : ℝ) =
        (((⌈(n : ℝ) * (m : ℝ)⌉₊ + i - 1 : ℕ) : ℤ) * m : ℤ) by push_cast; ring, Int.fract_intCast]
    have hnk : Int.fract ((n : ℝ) * (m : ℝ)) = 0 := by
      rw [show (n : ℝ) * (m : ℝ) = ((n : ℤ) * m : ℤ) by push_cast; ring, Int.fract_intCast]
    rw [hlhs, hnk, sub_zero, hbk, show (i : ℝ) * ((m - a : ℤ) : ℝ) = ((i : ℤ) * (m - a) : ℤ) by
      push_cast; ring, Int.fract_intCast]
  · push Not at h_int
    have hk_sq : k ^ 2 = (a : ℝ) * k + (b : ℝ) := by
      calc k ^ 2 = k * ((a : ℝ) + (b : ℝ) / k) := by rw [sq]; conv_rhs => rw [← hk_eq]
        _ = (a : ℝ) * k + (b : ℝ) := by field_simp [hk_ne]
    have hk_irr : Irrational k := irrational_of_sq_eq_int_add hk_sq h_int
    have hnk_fract_pos : 0 < Int.fract ((n : ℝ) * k) :=
      lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦
        (hk_irr.natCast_mul hn.ne').ne_int ⌊(n : ℝ) * k⌋
          (by linarith [Int.floor_add_fract ((n : ℝ) * k)])
    have hc_int : ⌈(n : ℝ) * k⌉ = ⌊(n : ℝ) * k⌋ + 1 := Int.ceil_eq_iff.mpr
      ⟨by push_cast; linarith [Int.floor_add_fract ((n : ℝ) * k)],
       by push_cast; linarith [Int.floor_add_fract ((n : ℝ) * k), Int.fract_lt_one ((n : ℝ) * k)]⟩
    rw [← Int.natCast_ceil_eq_ceil (by positivity : 0 ≤ (n : ℝ) * k)] at hc_int
    have hceil_nk : (⌈(n : ℝ) * k⌉₊ : ℝ) = (n : ℝ) * k + 1 - Int.fract ((n : ℝ) * k) := by
      have : (⌈(n : ℝ) * k⌉₊ : ℝ) = (⌊(n : ℝ) * k⌋ : ℝ) + 1 := by exact_mod_cast hc_int
      linarith [Int.floor_add_fract ((n : ℝ) * k)]
    have hc_real : ((⌈(n : ℝ) * k⌉₊ + i - 1 : ℕ) : ℝ) =
        (n : ℝ) * k + (i : ℝ) - Int.fract ((n : ℝ) * k) := by
      rw [Nat.cast_sub (by omega : 1 ≤ ⌈(n : ℝ) * k⌉₊ + i), Nat.cast_add, Nat.cast_one, hceil_nk]
      ring
    set c : ℕ := ⌈(n : ℝ) * k⌉₊ + i - 1
    have hprod : (c : ℝ) * k = (((c : ℤ) * a + (n : ℤ) * b : ℤ) : ℝ) +
        ((i : ℝ) - Int.fract ((n : ℝ) * k)) * ((b : ℝ) / k) := by
      calc (c : ℝ) * k = (c : ℝ) * ((a : ℝ) + (b : ℝ) / k) := by conv_lhs => rw [hk_eq]
        _ = (c : ℝ) * (a : ℝ) + ((n : ℝ) * k + (i : ℝ) - Int.fract ((n : ℝ) * k)) *
            ((b : ℝ) / k) := by rw [← hc_real]; ring
        _ = (((c : ℤ) * a + (n : ℤ) * b : ℤ) : ℝ) +
            ((i : ℝ) - Int.fract ((n : ℝ) * k)) * ((b : ℝ) / k) := by
          push_cast; field_simp [hk_ne]; ring
    rw [hprod, Int.fract_intCast_add]

theorem ithChild_countIndicator_eq {k : ℝ} (hk : 1 < k) {a b : ℤ}
    (hk_eq : k = (a : ℝ) + (b : ℝ) / k) {n : ℕ} (hn : 0 < n)
    {i : ℕ} (hi1 : 1 ≤ i) :
    countIndicator k (ithChild k n i) = quadCciFun k b i (countIndicator k n) := by
  rw [ithChild_def, child_countIndicator_eq hk hk_eq hn hi1]

/-! ### Grandparent Theorem (`thm:grand`, Repaired Sharp Statements and Node Corollaries) -/

theorem quadCciFun_injective {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b) (hb_hi : b < 1 + a)
    (hb_ne : b ≠ 0) (x : ℝ) :
    Function.Injective (fun i : ℕ ↦ quadCciFun (quadRoot a b) b i x) := by
  intro i j hij
  dsimp only at hij
  set k := quadRoot a b
  have hk_eq : (b : ℝ) / k = k - (a : ℝ) := by linarith [quadRoot_eq_add_div hb_lo]
  rw [quadCciFun_def, quadCciFun_def] at hij
  by_contra hne
  have hdiff : ((i : ℝ) - x) * ((b : ℝ) / k) - ((j : ℝ) - x) * ((b : ℝ) / k) =
      ((⌊((i : ℝ) - x) * ((b : ℝ) / k)⌋ - ⌊((j : ℝ) - x) * ((b : ℝ) / k)⌋ : ℤ) : ℝ) := by
    push_cast
    linarith [Int.floor_add_fract (((i : ℝ) - x) * ((b : ℝ) / k)),
      Int.floor_add_fract (((j : ℝ) - x) * ((b : ℝ) / k))]
  have hleft : (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * k - (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * (a : ℝ) =
      ((i : ℝ) - x) * ((b : ℝ) / k) - ((j : ℝ) - x) * ((b : ℝ) / k) := by
    rw [← mul_sub, ← hk_eq]; push_cast; ring
  have hlin : (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * k =
      (((i : ℤ) - (j : ℤ)) * a +
        (⌊((i : ℝ) - x) * ((b : ℝ) / k)⌋ - ⌊((j : ℝ) - x) * ((b : ℝ) / k)⌋) : ℤ) := by
    have hsub := hleft.trans hdiff; push_cast at hsub ⊢
    exact (eq_add_of_sub_eq hsub).trans (add_comm _ _)
  exact ((quadRoot_irrational ha hb_lo hb_hi hb_ne).intCast_mul
    (sub_ne_zero.mpr (by exact_mod_cast hne))).ne_int _ hlin

private lemma fract_mem_ceilRange_iff {k q y : ℝ} (hq_eq : q = Int.fract k)
    (hq_pos : 0 < q) (hq_lt : q < 1) :
    Int.fract y ∈ ceilRange k ↔ ∃ m : ℤ, y ≤ (m : ℝ) ∧ (m : ℝ) < y + q := by
  rw [mem_ceilRange_iff, ← hq_eq]
  constructor
  · rintro (h0 | ⟨hlo, _⟩)
    · exact ⟨⌊y⌋, by linarith [Int.floor_add_fract y],
        by linarith [Int.floor_add_fract y, hq_pos]⟩
    · refine ⟨⌊y⌋ + 1, ?_, ?_⟩ <;>
        · push_cast; linarith [Int.floor_add_fract y, Int.fract_lt_one y]
  · rintro ⟨m, hm1, hm2⟩
    rcases eq_or_lt_of_le hm1 with rfl | hlt
    · exact Or.inl (Int.fract_intCast m)
    · have hm_lt : m < ⌊y⌋ + 2 := by
        rw [← Int.cast_lt (R := ℝ)]; push_cast
        linarith [Int.floor_add_fract y, Int.fract_lt_one y]
      have hm_eq : m = ⌊y⌋ + 1 := by have := Int.floor_lt.mpr hlt; omega
      have hcast : (m : ℝ) = (⌊y⌋ : ℝ) + 1 := by exact_mod_cast hm_eq
      exact Or.inr ⟨by linarith [Int.floor_add_fract y], Int.fract_lt_one y⟩

private lemma ceil_eq_of_mem_ico {y q : ℝ} {m : ℤ} (hq_lt : q < 1)
    (hm1 : y ≤ (m : ℝ)) (hm2 : (m : ℝ) < y + q) : ⌈y⌉ = m :=
  Int.ceil_eq_iff.mpr ⟨by linarith, hm1⟩

private lemma exists_ico_step {u : ℕ → ℝ} {y : ℝ} :
    ∀ h : ℕ, u 1 ≤ y → y < u (h + 1) → ∃ i ∈ Finset.Icc 1 h, u i ≤ y ∧ y < u (i + 1)
  | 0, h1, h2 => by linarith
  | h + 1, h1, h2 => by
    rcases lt_or_ge y (u (h + 1)) with hlt | hge
    · obtain ⟨i, hi, hui⟩ := exists_ico_step h h1 hlt
      exact ⟨i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ h)⟩, hui⟩
    · exact ⟨h + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos h, le_rfl⟩, hge, h2⟩

private lemma fract_neg_mem_floorRange_iff {k q y : ℝ} (hq_eq : q = 1 - Int.fract k)
    (hq_lt : q < 1) :
    Int.fract (-y) ∈ floorRange k ↔ ∃ m : ℤ, y < (m : ℝ) ∧ (m : ℝ) ≤ y + q := by
  rw [mem_floorRange_iff, ← hq_eq]
  constructor
  · rintro ⟨hpos, hle⟩
    exact ⟨-⌊-y⌋, by push_cast; linarith [Int.floor_add_fract (-y)],
      by push_cast; linarith [Int.floor_add_fract (-y)]⟩
  · rintro ⟨m, hm1, hm2⟩
    have hfl : ⌊-y⌋ = -m := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hfr : Int.fract (-y) = (m : ℝ) - y := by rw [Int.fract, hfl]; push_cast; ring
    rw [hfr]; exact ⟨by linarith, by linarith⟩

private lemma floor_add_one_eq_of_mem_ioc {y q : ℝ} {m : ℤ} (hq_lt : q < 1)
    (hm1 : y < (m : ℝ)) (hm2 : (m : ℝ) ≤ y + q) : ⌊y⌋ + 1 = m := by
  have hfl_lt : ⌊y⌋ < m := Int.floor_lt.mpr hm1
  have hm_lt : m < ⌊y⌋ + 2 := by
    rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith [Int.floor_add_fract y, Int.fract_lt_one y]
  omega

private lemma exists_ioc_step {w : ℕ → ℝ} {y : ℝ} :
    ∀ h : ℕ, w 1 < y → y ≤ w (h + 1) → ∃ i ∈ Finset.Icc 1 h, w i < y ∧ y ≤ w (i + 1)
  | 0, h1, h2 => by linarith
  | h + 1, h1, h2 => by
    rcases le_or_gt y (w (h + 1)) with hle | hgt
    · obtain ⟨i, hi, hwi⟩ := exists_ioc_step h h1 hle
      exact ⟨i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ h)⟩, hwi⟩
    · exact ⟨h + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos h, le_rfl⟩, hgt, h2⟩

private lemma card_children_filter_eq {a b : ℤ} (hk_gt : 1 < quadRoot a b)
    (hk_eq : quadRoot a b = (a : ℝ) + (b : ℝ) / quadRoot a b) {n : ℕ} (hn : 0 < n)
    (S : Set ℝ) :
    (@Finset.filter ℕ (fun c ↦ countIndicator (quadRoot a b) c ∈ S)
      (Classical.decPred _) (children (quadRoot a b) n)).card =
      (@Finset.filter ℕ
        (fun i ↦ quadCciFun (quadRoot a b) b i (countIndicator (quadRoot a b) n) ∈ S)
        (Classical.decPred _)
        (activeChildIndices (quadRoot a b) (countIndicator (quadRoot a b) n))).card := by
  classical
  set k := quadRoot a b
  rw [children_eq_image_ithChild hk_gt n, childCount_eq_activeChildCount_quad hk_gt hk_eq hn,
    ← activeChildIndices_def, Finset.filter_image, Finset.card_image_of_injOn]
  · congr 1; ext i; simp only [Finset.mem_filter, mem_activeChildIndices_iff]
    exact ⟨fun ⟨h, hm⟩ ↦ ⟨h, ithChild_countIndicator_eq hk_gt hk_eq hn h.1 ▸ hm⟩,
      fun ⟨h, hm⟩ ↦ ⟨h, (ithChild_countIndicator_eq hk_gt hk_eq hn h.1).symm ▸ hm⟩⟩
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_filter, mem_activeChildIndices_iff] at hi hj
    rw [ithChild_def, ithChild_def] at hij; omega

/-- Grandparent theorem (positive $b$ case): for $a \ge 1$ and $0 < b < 1 + a$,
$k = (a + \sqrt{a^2 + 4b})/2$, and every $x \in [0, 1) \setminus \{1 - \{k\}\}$, exactly $b$
indices $i \in \{1, \dots, \mathrm{activeChildCount}(k, x)\}$ satisfy
$f_i(x) \in \mathrm{ceilRange}(k)$, and the values $f_i(x)$ are pairwise distinct. -/
theorem grandparent_pos {a b : ℤ} (ha : 1 ≤ a) (hb_pos : 0 < b) (hb_hi : b < 1 + a)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hx_ne : x ≠ 1 - Int.fract (quadRoot a b)) :
    (@Finset.filter ℕ (fun i ↦ quadCciFun (quadRoot a b) b i x ∈ ceilRange (quadRoot a b))
      (Classical.decPred _) (activeChildIndices (quadRoot a b) x)).card = b.toNat ∧
      Set.InjOn (fun i ↦ quadCciFun (quadRoot a b) b i x)
        (activeChildIndices (quadRoot a b) x) := by
  classical
  set k := quadRoot a b
  set q := Int.fract k
  have hb_lo : 1 - a < b := by omega
  have hk_gt : 1 < k := quadRoot_gt_one hb_lo
  have hq_eq : q = (b : ℝ) / k := fract_quadRoot_pos hb_pos hb_hi
  have hq_pos : 0 < q := by
    rw [hq_eq]; exact div_pos (by exact_mod_cast hb_pos) (zero_lt_one.trans hk_gt)
  have hq_lt : q < 1 := Int.fract_lt_one k
  have hk_eq : k = (a : ℝ) + q := by linarith [quadRoot_eq_add_div hb_lo, hq_eq]
  have haq : (a : ℝ) * q + q ^ 2 = (b : ℝ) := by
    calc (a : ℝ) * q + q ^ 2 = k * q := by rw [hk_eq]; ring
      _ = (b : ℝ) := by rw [hq_eq, mul_div_cancel₀ _ (zero_lt_one.trans hk_gt).ne']
  let u : ℕ → ℝ := fun i ↦ ((i : ℝ) - x) * q
  have hu_step : ∀ i : ℕ, u (i + 1) = u i + q := fun i ↦ by dsimp [u]; push_cast; ring
  have hu_mono : Monotone u := fun i j hij ↦ by
    dsimp [u]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hij) x) hq_pos.le
  have hu1_pos : 0 < u 1 := by dsimp [u]; rw [Nat.cast_one]; nlinarith [hx.2]
  have hu1_lt : u 1 < 1 := by dsimp [u]; rw [Nat.cast_one]; nlinarith [hx.1]
  set h := activeChildCount k x
  have hh_bounds : (b : ℝ) < u (h + 1) ∧ u (h + 1) < (b : ℝ) + 1 := by
    have ha_cast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ a)
    by_cases hcci : x ∈ cciCeilRange k
    · have hh_eq : (h : ℝ) = (a : ℝ) + 1 := by
        rw [show h = activeChildCount k x from rfl, activeChildCount_def,
          ite_eq_left_iff.mpr (fun h0 ↦ absurd hcci h0),
          ceil_quadRoot_pos hb_pos hb_hi, Nat.cast_add, Nat.cast_one, ha_cast]
      rw [mem_cciCeilRange_iff] at hcci
      rw [show u (h + 1) = ((a : ℝ) + 2 - x) * q by dsimp [u]; push_cast [hh_eq]; ring]
      constructor <;> nlinarith [hx.2, hcci.1]
    · have hh_eq : (h : ℝ) = (a : ℝ) := by
        rw [show h = activeChildCount k x from rfl, activeChildCount_def,
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hcci), floor_quadRoot_pos hb_pos hb_hi, ha_cast]
      rw [mem_cciCeilRange_iff, not_and_or, not_lt] at hcci
      have hx_le : x ≤ 1 - q := hcci.resolve_right (not_not.mpr hx.2.le)
      have hx_lt : x < 1 - q := lt_of_le_of_ne hx_le hx_ne
      rw [show u (h + 1) = ((a : ℝ) + 1 - x) * q by dsimp [u]; push_cast [hh_eq]; ring]
      constructor <;> nlinarith [hx.1, hx_lt]
  have h_bij : ((activeChildIndices k x).filter
      (fun i ↦ quadCciFun k b i x ∈ ceilRange k)).card = (Finset.Icc 1 b.toNat).card := by
    refine Finset.card_bij (fun i _ ↦ ⌈u i⌉.toNat) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter, mem_activeChildIndices_iff, quadCciFun_def, ← hq_eq] at hi
      obtain ⟨m, hm1, hm2⟩ := (fract_mem_ceilRange_iff rfl hq_pos hq_lt).mp hi.2
      have huh : u i + q ≤ u (h + 1) := hu_step i ▸ hu_mono (Nat.add_le_add_right hi.1.2 1)
      have hm_lo : 1 ≤ m := Int.lt_iff_add_one_le.mp
        (by exact_mod_cast hu1_pos.trans_le ((hu_mono hi.1.1).trans hm1))
      have hm_lt : m < b + 1 := by exact_mod_cast (hm2.trans_le huh).trans hh_bounds.2
      rw [Finset.mem_Icc, ceil_eq_of_mem_ico hq_lt hm1 hm2]; omega
    · intro i hi j hj hij
      rw [Finset.mem_filter, mem_activeChildIndices_iff, quadCciFun_def, ← hq_eq] at hi hj
      obtain ⟨mi, hmi1, hmi2⟩ := (fract_mem_ceilRange_iff rfl hq_pos hq_lt).mp hi.2
      obtain ⟨mj, hmj1, hmj2⟩ := (fract_mem_ceilRange_iff rfl hq_pos hq_lt).mp hj.2
      have hmi0 : 0 ≤ mi :=
        Int.le_of_lt (by exact_mod_cast hu1_pos.trans_le ((hu_mono hi.1.1).trans hmi1))
      have hmj0 : 0 ≤ mj :=
        Int.le_of_lt (by exact_mod_cast hu1_pos.trans_le ((hu_mono hj.1.1).trans hmj1))
      rw [ceil_eq_of_mem_ico hq_lt hmi1 hmi2, ceil_eq_of_mem_ico hq_lt hmj1 hmj2] at hij
      have hm_eq : (mi : ℝ) = (mj : ℝ) := by exact_mod_cast (by omega : mi = mj)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso; linarith [hu_step i ▸ hu_mono hlt]
      · rfl
      · exfalso; linarith [hu_step j ▸ hu_mono hgt]
    · intro m_nat hm_mem
      rw [Finset.mem_Icc] at hm_mem; set m : ℤ := (m_nat : ℤ)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by dsimp [m]; exact_mod_cast hm_mem.1
      have hmb : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : m ≤ b)
      obtain ⟨i, hi, hui1, hui2⟩ :=
        exists_ico_step h (hu1_lt.le.trans hm1) (hmb.trans_lt hh_bounds.1)
      refine ⟨i, Finset.mem_filter.mpr ⟨activeChildIndices_def k x ▸ hi, ?_⟩, ?_⟩
      · rw [quadCciFun_def, ← hq_eq]
        exact (fract_mem_ceilRange_iff rfl hq_pos hq_lt).mpr ⟨m, hui1, by linarith [hu_step i]⟩
      · rw [ceil_eq_of_mem_ico hq_lt hui1 (by linarith [hu_step i])]; simp [m]
  exact ⟨by rw [h_bij, Nat.card_Icc]; omega,
    (quadCciFun_injective ha hb_lo hb_hi hb_pos.ne' x).injOn⟩

/-- Node-level corollary of `grandparent_pos`: for every $n \ge 1$ and $0 < b < 1 + a$,
precisely $b$ children of $n$ have count indicator in `ceilRange`. -/
theorem grandparent_pos_node {a b : ℤ} (ha : 1 ≤ a) (hb_pos : 0 < b) (hb_hi : b < 1 + a)
    {n : ℕ} (hn : 0 < n) :
    (@Finset.filter ℕ (fun c ↦ countIndicator (quadRoot a b) c ∈ ceilRange (quadRoot a b))
      (Classical.decPred _) (children (quadRoot a b) n)).card = b.toNat := by
  classical
  set k := quadRoot a b; have hb_lo : 1 - a < b := by omega
  have hx : countIndicator k n ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨countIndicator_nonneg k n, countIndicator_lt_one k n⟩
  have hx_ne : countIndicator k n ≠ 1 - Int.fract k := fun heq ↦ by
    have h3 : Int.fract ((n : ℝ) * k) = 1 - Int.fract k := by rwa [← countIndicator_def]
    have hfl : ((n + 1 : ℕ) : ℝ) * k = ((⌊(n : ℝ) * k⌋ + ⌊k⌋ + 1 : ℤ) : ℝ) := by
      push_cast; linarith [Int.floor_add_fract ((n : ℝ) * k), Int.floor_add_fract k]
    exact ((quadRoot_irrational ha hb_lo hb_hi hb_pos.ne').natCast_mul
      (Nat.succ_ne_zero n)).ne_int _ hfl
  rw [card_children_filter_eq
    (quadRoot_gt_one hb_lo) (quadRoot_eq_add_div hb_lo) hn (ceilRange k)]
  exact (grandparent_pos ha hb_pos hb_hi hx hx_ne).1

/-- Grandparent theorem (negative $b$ case): for $a \ge 1$ and $1 - a < b < 0$,
$k = (a + \sqrt{a^2 + 4b})/2$, and every $x \in [0, 1)$, exactly $|b|$ indices
$i \in \{1, \dots, \mathrm{activeChildCount}(k, x)\}$ satisfy $f_i(x) \in \mathrm{floorRange}(k)$,
and the values $f_i(x)$ are pairwise distinct. -/
theorem grandparent_neg {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b) (hb_neg : b < 0)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (@Finset.filter ℕ (fun i ↦ quadCciFun (quadRoot a b) b i x ∈ floorRange (quadRoot a b))
      (Classical.decPred _) (activeChildIndices (quadRoot a b) x)).card = (-b).toNat ∧
      Set.InjOn (fun i ↦ quadCciFun (quadRoot a b) b i x)
        (activeChildIndices (quadRoot a b) x) := by
  classical
  set k := quadRoot a b
  set q := 1 - Int.fract k
  have hk_gt : 1 < k := quadRoot_gt_one hb_lo
  have hq_eq : q = -(b : ℝ) / k := one_sub_fract_quadRoot_neg ha hb_lo hb_neg
  have hq_pos : 0 < q := by
    rw [hq_eq]; exact div_pos (by exact_mod_cast (by omega : 0 < -b)) (zero_lt_one.trans hk_gt)
  have hq_lt : q < 1 := by
    have hk_irr := quadRoot_irrational ha hb_lo (by omega) hb_neg.ne
    have hfr_pos : 0 < Int.fract k := lt_of_le_of_ne (Int.fract_nonneg k) fun h0 ↦
      hk_irr.ne_int ⌊k⌋ (by linarith [Int.floor_add_fract k])
    dsimp [q]; linarith
  have hbk_eq : (b : ℝ) / k = -q := by rw [hq_eq]; ring
  have hk_eq : k = (a : ℝ) - q := by
    have h := quadRoot_eq_add_div hb_lo; change k = (a : ℝ) + (b : ℝ) / k at h; linarith
  have haq : (a : ℝ) * q - q ^ 2 = -(b : ℝ) := by
    calc (a : ℝ) * q - q ^ 2 = k * q := by rw [hk_eq]; ring
      _ = -(b : ℝ) := by rw [hq_eq, mul_div_cancel₀ _ (zero_lt_one.trans hk_gt).ne']
  let w : ℕ → ℝ := fun i ↦ ((i : ℝ) - x) * q
  have hw_step : ∀ i : ℕ, w (i + 1) = w i + q := fun i ↦ by dsimp [w]; push_cast; ring
  have hw_mono : Monotone w := fun i j hij ↦ by
    dsimp [w]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hij) x) hq_pos.le
  have hw1_pos : 0 < w 1 := by dsimp [w]; rw [Nat.cast_one]; nlinarith [hx.2]
  have hw1_lt : w 1 < 1 := by dsimp [w]; rw [Nat.cast_one]; nlinarith [hx.1]
  set h := activeChildCount k x
  have hh_bounds : ((-b : ℤ) : ℝ) ≤ w (h + 1) ∧ w (h + 1) < ((-b : ℤ) : ℝ) + 1 := by
    have ha2 : 2 ≤ a := by omega
    have ha_cast : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ a)
    have ham1_cast : (((a.toNat - 1 : ℕ) : ℝ)) = (a : ℝ) - 1 := by
      rw [show (a.toNat - 1 : ℕ) = (a - 1).toNat by omega]
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ a - 1)
    by_cases hcci : x ∈ cciCeilRange k
    · have hh_eq : (h : ℝ) = (a : ℝ) := by
        rw [show h = activeChildCount k x from rfl, activeChildCount_def,
          ite_eq_left_iff.mpr (fun h0 ↦ absurd hcci h0),
          ceil_quadRoot_neg ha hb_lo hb_neg, ha_cast]
      rw [mem_cciCeilRange_iff] at hcci
      rw [show w (h + 1) = ((a : ℝ) + 1 - x) * q by dsimp [w]; push_cast [hh_eq]; ring]
      push_cast; constructor <;> nlinarith [hx.2, hcci.1]
    · have hh_eq : (h : ℝ) = (a : ℝ) - 1 := by
        rw [show h = activeChildCount k x from rfl, activeChildCount_def,
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hcci), floor_quadRoot_neg ha hb_lo hb_neg,
          ham1_cast]
      rw [mem_cciCeilRange_iff, not_and_or, not_lt] at hcci
      have hx_le : x ≤ q := hcci.resolve_right (not_not.mpr hx.2.le)
      rw [show w (h + 1) = ((a : ℝ) - x) * q by dsimp [w]; push_cast [hh_eq]; ring]
      push_cast; constructor <;> nlinarith [hx.1, hx_le]
  have h_bij : ((activeChildIndices k x).filter
      (fun i ↦ quadCciFun k b i x ∈ floorRange k)).card = (Finset.Icc 1 (-b).toNat).card := by
    refine Finset.card_bij (fun i _ ↦ (⌊w i⌋ + 1).toNat) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter, mem_activeChildIndices_iff, quadCciFun_def, hbk_eq] at hi
      have hfr : Int.fract (-(w i)) ∈ floorRange k := by convert hi.2 using 2; dsimp [w]; ring
      obtain ⟨m, hm1, hm2⟩ := (fract_neg_mem_floorRange_iff rfl hq_lt).mp hfr
      have hwh : w i + q ≤ w (h + 1) := hw_step i ▸ hw_mono (Nat.add_le_add_right hi.1.2 1)
      have hm_lo : 1 ≤ m := Int.lt_iff_add_one_le.mp
        (by exact_mod_cast hw1_pos.trans ((hw_mono hi.1.1).trans_lt hm1))
      have hm_lt : m < -b + 1 := by exact_mod_cast (hm2.trans hwh).trans_lt hh_bounds.2
      rw [Finset.mem_Icc, floor_add_one_eq_of_mem_ioc hq_lt hm1 hm2]; omega
    · intro i hi j hj hij
      rw [Finset.mem_filter, mem_activeChildIndices_iff, quadCciFun_def, hbk_eq] at hi hj
      have hfri : Int.fract (-(w i)) ∈ floorRange k := by convert hi.2 using 2; dsimp [w]; ring
      have hfrj : Int.fract (-(w j)) ∈ floorRange k := by convert hj.2 using 2; dsimp [w]; ring
      obtain ⟨mi, hmi1, hmi2⟩ := (fract_neg_mem_floorRange_iff rfl hq_lt).mp hfri
      obtain ⟨mj, hmj1, hmj2⟩ := (fract_neg_mem_floorRange_iff rfl hq_lt).mp hfrj
      have hmi0 : 0 ≤ mi :=
        Int.le_of_lt (by exact_mod_cast hw1_pos.trans ((hw_mono hi.1.1).trans_lt hmi1))
      have hmj0 : 0 ≤ mj :=
        Int.le_of_lt (by exact_mod_cast hw1_pos.trans ((hw_mono hj.1.1).trans_lt hmj1))
      rw [floor_add_one_eq_of_mem_ioc hq_lt hmi1 hmi2,
        floor_add_one_eq_of_mem_ioc hq_lt hmj1 hmj2] at hij
      have hm_eq : (mi : ℝ) = (mj : ℝ) := by exact_mod_cast (by omega : mi = mj)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso; linarith [hw_step i ▸ hw_mono hlt]
      · rfl
      · exfalso; linarith [hw_step j ▸ hw_mono hgt]
    · intro m_nat hm_mem
      rw [Finset.mem_Icc] at hm_mem; set m : ℤ := (m_nat : ℤ)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by dsimp [m]; exact_mod_cast hm_mem.1
      have hmb : (m : ℝ) ≤ ((-b : ℤ) : ℝ) := by exact_mod_cast (by omega : m ≤ -b)
      obtain ⟨i, hi, hwi1, hwi2⟩ :=
        exists_ioc_step h (hw1_lt.trans_le hm1) (hmb.trans hh_bounds.1)
      refine ⟨i, Finset.mem_filter.mpr ⟨activeChildIndices_def k x ▸ hi, ?_⟩, ?_⟩
      · rw [quadCciFun_def, hbk_eq]
        have hfr : Int.fract (-(w i)) ∈ floorRange k :=
          (fract_neg_mem_floorRange_iff rfl hq_lt).mpr ⟨m, hwi1, by linarith [hw_step i]⟩
        convert hfr using 2; dsimp [w]; ring
      · rw [floor_add_one_eq_of_mem_ioc hq_lt hwi1 (by linarith [hw_step i])]; simp [m]
  exact ⟨by rw [h_bij, Nat.card_Icc]; omega,
    (quadCciFun_injective ha hb_lo (by omega) hb_neg.ne x).injOn⟩

/-- Node-level corollary of `grandparent_neg`: for every $n \ge 1$ and $1 - a < b < 0$,
precisely $|b|$ children of $n$ have count indicator in `floorRange`. -/
theorem grandparent_neg_node {a b : ℤ} (ha : 1 ≤ a) (hb_lo : 1 - a < b) (hb_neg : b < 0)
    {n : ℕ} (hn : 0 < n) :
    (@Finset.filter ℕ (fun c ↦ countIndicator (quadRoot a b) c ∈ floorRange (quadRoot a b))
      (Classical.decPred _) (children (quadRoot a b) n)).card = (-b).toNat := by
  classical
  set k := quadRoot a b
  have hx : countIndicator k n ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨countIndicator_nonneg k n, countIndicator_lt_one k n⟩
  rw [card_children_filter_eq
    (quadRoot_gt_one hb_lo) (quadRoot_eq_add_div hb_lo) hn (floorRange k)]
  exact (grandparent_neg ha hb_lo hb_neg hx).1

/-! ### Compiling Errata Counterexamples for `thm:grand` (`main.tex:411`) -/

/-- Boundary counterexample `(a, b) = (1, 0)` and `(2, -1)`: both satisfy
`1 ≤ a ∧ 1 - a ≤ b ∧ b ≤ a - 1`, yet `quadRoot a b = 1` (violating `k > 1`). -/
theorem errata_grand_k_eq_one :
    ((1 : ℤ) ≤ 1 ∧ 1 - 1 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ 1 - 1 ∧ quadRoot 1 0 = 1) ∧
      ((1 : ℤ) ≤ 2 ∧ 1 - 2 ≤ (-1 : ℤ) ∧ (-1 : ℤ) ≤ 2 - 1 ∧ quadRoot 2 (-1) = 1) := by
  refine ⟨⟨by omega, by omega, by omega, ?_⟩, ⟨by omega, by omega, by omega, ?_⟩⟩ <;>
    · rw [quadRoot_def]; norm_num

/-- Boundary counterexample `(a, b) = (3, -2)`: `quadRoot 3 (-2) = 2`, so at `x = 0` there are
`0 ≠ 2` active indices in `floorRange 2`, and across all `x ∈ [0, 1)` the two branches collapse to
a single curve (`f₁(x) = f₂(x)`), yielding at most `1 ≠ 2` distinct lines in `floorRange 2`. -/
theorem errata_grand_boundary_int_neg :
    (1 : ℤ) ≤ 3 ∧ 1 - 3 ≤ (-2 : ℤ) ∧ (-2 : ℤ) ≤ 3 - 1 ∧ (-2 : ℤ) < 0 ∧
      1 < quadRoot 3 (-2) ∧
      (@Finset.filter ℕ (fun i ↦ quadCciFun (quadRoot 3 (-2)) (-2) i 0 ∈
          floorRange (quadRoot 3 (-2))) (Classical.decPred _)
        (activeChildIndices (quadRoot 3 (-2)) 0)).card = 0 ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1,
        quadCciFun (quadRoot 3 (-2)) (-2) 1 x = quadCciFun (quadRoot 3 (-2)) (-2) 2 x ∧
        ((@Finset.filter ℕ (fun i ↦ quadCciFun (quadRoot 3 (-2)) (-2) i x ∈
            floorRange (quadRoot 3 (-2))) (Classical.decPred _)
          (activeChildIndices (quadRoot 3 (-2)) x)).image
          (fun i ↦ quadCciFun (quadRoot 3 (-2)) (-2) i x)).card ≤ 1) := by
  classical
  have hk2 : quadRoot 3 (-2) = 2 := by rw [quadRoot_def]; norm_num
  have hfl2 : ∀ y : ℝ, y ∈ floorRange (quadRoot 3 (-2)) ↔ 0 < y ∧ y ≤ 1 := fun y ↦ by
    rw [mem_floorRange_iff, hk2]; norm_num
  have h_cci : ∀ (i : ℕ) (x : ℝ), quadCciFun (quadRoot 3 (-2)) (-2) i x = Int.fract x := by
    intro i x; rw [quadCciFun_def, hk2]
    rw [show ((i : ℝ) - x) * (((-2 : ℤ) : ℝ) / 2) = x + ((-(i : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Int.fract_add_intCast]
  refine ⟨by omega, by omega, by omega, by omega, by linarith, ?_, fun x _ ↦ ?_⟩
  · have hact0 : activeChildIndices (quadRoot 3 (-2)) 0 = Finset.Icc 1 2 := by
      rw [activeChildIndices_def, activeChildCount_def, hk2]; split_ifs <;> norm_num
    rw [hact0]; simp [h_cci, Int.fract_zero, hfl2]
  · refine ⟨by rw [h_cci, h_cci], ?_⟩
    have hsub : (((activeChildIndices (quadRoot 3 (-2)) x).filter
        (fun i ↦ quadCciFun (quadRoot 3 (-2)) (-2) i x ∈ floorRange (quadRoot 3 (-2)))).image
        (fun i ↦ quadCciFun (quadRoot 3 (-2)) (-2) i x)) ⊆ ({Int.fract x} : Finset ℝ) := by
      intro y hy; rw [Finset.mem_image] at hy; obtain ⟨i, _, rfl⟩ := hy
      rw [h_cci, Finset.mem_singleton]
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Boundary counterexample `(a, b) = (2, 0)`: `quadRoot 2 0 = 2`, so for every `x ∈ [0, 1)`
there are `2 ≠ 0` active indices in `ceilRange 2 = {0}`, `f₁(x) = f₂(x) = 0`, and `0` indices
in `cciCeilRange 2 = ∅`. -/
theorem errata_grand_boundary_zero :
    (1 : ℤ) ≤ 2 ∧ 1 - 2 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ 2 - 1 ∧ (0 : ℤ) ≤ 0 ∧
      1 < quadRoot 2 0 ∧
      (∀ x ∈ Set.Ico (0 : ℝ) 1,
        (@Finset.filter ℕ (fun i ↦ quadCciFun (quadRoot 2 0) 0 i x ∈ ceilRange (quadRoot 2 0))
          (Classical.decPred _) (activeChildIndices (quadRoot 2 0) x)).card = 2 ∧
        quadCciFun (quadRoot 2 0) 0 1 x = quadCciFun (quadRoot 2 0) 0 2 x ∧
        (@Finset.filter ℕ (fun i ↦ quadCciFun (quadRoot 2 0) 0 i x ∈ cciCeilRange (quadRoot 2 0))
          (Classical.decPred _) (activeChildIndices (quadRoot 2 0) x)).card = 0) := by
  classical
  have hk2 : quadRoot 2 0 = 2 := quadRoot_zero (by omega) rfl
  have hact2 : ∀ x : ℝ, activeChildIndices (quadRoot 2 0) x = Finset.Icc 1 2 := fun x ↦ by
    rw [activeChildIndices_def, activeChildCount_def, hk2]; split_ifs <;> norm_num
  have hcci0 : ∀ (i : ℕ) (x : ℝ), quadCciFun (quadRoot 2 0) 0 i x = 0 := fun i x ↦ by
    rw [quadCciFun_def]; simp
  have h0_ceil : (0 : ℝ) ∈ ceilRange (quadRoot 2 0) := by rw [mem_ceilRange_iff]; exact Or.inl rfl
  have h0_not : (0 : ℝ) ∉ cciCeilRange (quadRoot 2 0) := by
    rw [mem_cciCeilRange_iff, hk2]; norm_num
  refine ⟨by omega, by omega, by omega, by omega, by linarith, fun x _ ↦ ?_⟩
  rw [hact2 x]; simp only [hcci0, h0_ceil, h0_not]; exact ⟨by simp, trivial, by simp⟩

/-- Boundary threshold counterexample `(a, b) = (2, 1)` at `x = 1 - Int.fract (quadRoot 2 1)`:
`x ∈ [0, 1)`, yet `0 ≠ 1` active indices fall in `ceilRange (quadRoot 2 1)`. -/
theorem errata_grand_boundary_threshold :
    (1 : ℤ) ≤ 2 ∧ 1 - 2 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ 2 - 1 ∧ (0 : ℤ) < 1 ∧
      1 < quadRoot 2 1 ∧
      let x := 1 - Int.fract (quadRoot 2 1)
      x ∈ Set.Ico (0 : ℝ) 1 ∧
      (@Finset.filter ℕ (fun i ↦ quadCciFun (quadRoot 2 1) 1 i x ∈ ceilRange (quadRoot 2 1))
        (Classical.decPred _) (activeChildIndices (quadRoot 2 1) x)).card = 0 := by
  classical
  set k := quadRoot 2 1
  set q := Int.fract k
  set x := 1 - q
  have hbounds : (2 : ℝ) < k ∧ k < 3 := by
    have h := quadRoot_bounds_pos (a := 2) (b := 1) (by omega) (by omega)
    push_cast at h; exact ⟨h.1, by linarith [h.2]⟩
  have hfl : ⌊k⌋ = 2 := by rw [Int.floor_eq_iff]; norm_num; exact ⟨hbounds.1.le, hbounds.2⟩
  have hq_eq : q = k - 2 := by dsimp [q]; rw [Int.fract, hfl]; norm_num
  have hq_sq : q ^ 2 = 1 - 2 * q := by
    have hsq := quadRoot_sq (a := 2) (b := 1) (by omega); push_cast at hsq
    change k ^ 2 = 2 * k + 1 at hsq; rw [hq_eq]
    linarith [show (k - 2) ^ 2 = k ^ 2 - 4 * k + 4 by ring]
  have hq_inv : (1 : ℝ) / k = q := by
    have h := fract_quadRoot_pos (a := 2) (b := 1) (by omega) (by omega)
    push_cast at h; exact h.symm
  have hx_not_cci : x ∉ cciCeilRange k := by
    rw [mem_cciCeilRange_iff]; rintro ⟨hlo, _⟩; dsimp [x] at hlo; linarith
  have hact : activeChildIndices k x = Finset.Icc 1 2 := by
    rw [activeChildIndices_def, activeChildCount_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx_not_cci),
      floor_quadRoot_pos (a := 2) (b := 1) (by omega) (by omega)]; rfl
  have hf1 : quadCciFun k 1 1 x = q ^ 2 := by
    rw [quadCciFun_def, Int.cast_one, Nat.cast_one, hq_inv,
      show (1 - x) * q = q ^ 2 by dsimp [x]; ring]
    exact Int.fract_eq_self.mpr ⟨by positivity, by nlinarith [hbounds.1, hbounds.2]⟩
  have hf2 : quadCciFun k 1 2 x = 1 - q := by
    rw [quadCciFun_def, Int.cast_one, show ((2 : ℕ) : ℝ) = 2 by norm_num, hq_inv,
      show (2 - x) * q = 1 - q by
        dsimp [x]; linarith [hq_sq, show (2 - (1 - q)) * q = q + q ^ 2 by ring]]
    exact Int.fract_eq_self.mpr ⟨by linarith [hbounds.2], by linarith [hbounds.1]⟩
  refine ⟨by omega, by omega, by omega, by omega, quadRoot_gt_one (by omega),
    ⟨by linarith [hbounds.2], by linarith [hbounds.1]⟩, ?_⟩
  rw [hact, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi; rw [Finset.mem_Icc] at hi
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · rw [hf1, mem_ceilRange_iff]; rintro (h0 | ⟨hlo, _⟩) <;> nlinarith [hbounds.1, hbounds.2]
  · rw [hf2, mem_ceilRange_iff]; rintro (h0 | ⟨hlo, _⟩) <;> linarith [hbounds.1, hbounds.2]

/-- Half-open `cciCeilRange` counterexample `(a, b) = (5, 3)` at `x = 2 - 1 / {k}`:
`x ∈ [0, 1)`, yet `0 = f₂(x) ∉ (1 - {k}, 1]`, leaving only `2 ≠ 3` active indices in
`cciCeilRange (quadRoot 5 3)`. -/
theorem errata_grand_cciCeilRange_zero :
    (1 : ℤ) ≤ 5 ∧ 1 - 5 ≤ (3 : ℤ) ∧ (3 : ℤ) ≤ 5 - 1 ∧ (0 : ℤ) < 3 ∧
      1 < quadRoot 5 3 ∧
      let x := 2 - 1 / Int.fract (quadRoot 5 3)
      x ∈ Set.Ico (0 : ℝ) 1 ∧
      (@Finset.filter ℕ (fun i ↦ quadCciFun (quadRoot 5 3) 3 i x ∈ cciCeilRange (quadRoot 5 3))
        (Classical.decPred _) (activeChildIndices (quadRoot 5 3) x)).card = 2 := by
  classical
  set k := quadRoot 5 3
  set q := Int.fract k
  set x := 2 - 1 / q
  have hk_bounds : (5 : ℝ) < k ∧ k < 6 := by
    have h := quadRoot_bounds_pos (a := 5) (b := 3) (by omega) (by omega)
    push_cast at h; exact ⟨h.1, by linarith [h.2]⟩
  have hfl : ⌊k⌋ = 5 := by rw [Int.floor_eq_iff]; norm_num; exact ⟨hk_bounds.1.le, hk_bounds.2⟩
  have hq_eq : q = k - 5 := by dsimp [q]; rw [Int.fract, hfl]; norm_num
  have hq_bounds : (13 : ℝ) / 25 < q ∧ q < 11 / 20 := by
    have hsq : k ^ 2 = 5 * k + 3 := by
      have h := quadRoot_sq (a := 5) (b := 3) (by omega); push_cast at h; exact h
    have hk_lo : 552 / 100 < k := by nlinarith
    have hk_hi : k < 555 / 100 := by nlinarith
    constructor <;> linarith
  have hq_pos : 0 < q := by linarith [hq_bounds.1]
  have hbk : (3 : ℝ) / k = q := by
    have h := fract_quadRoot_pos (a := 5) (b := 3) (by omega) (by omega)
    push_cast at h; exact h.symm
  have hinv2 : 1 / q < 2 := (div_lt_iff₀ hq_pos).mpr (by linarith [hq_bounds.1])
  have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 := by
    have hinv1 : 1 < 1 / q := (one_lt_div hq_pos).mpr (by linarith [hq_bounds.2])
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hx_not_cci : x ∉ cciCeilRange k := by
    rw [mem_cciCeilRange_iff]
    have h_diff : (x - (1 - q)) * q = q ^ 2 + q - 1 := by
      dsimp [x]; field_simp [hq_pos.ne']; ring
    rintro ⟨hgt, _⟩
    nlinarith [hq_pos, hq_bounds.2, h_diff]
  have hact : activeChildIndices k x = Finset.Icc 1 5 := by
    rw [activeChildIndices_def, activeChildCount_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx_not_cci),
      floor_quadRoot_pos (a := 5) (b := 3) (by omega) (by omega)]; rfl
  have hf_val : ∀ i : ℕ, quadCciFun k 3 i x = Int.fract (((i : ℝ) - 2) * q + 1) := fun i ↦ by
    rw [quadCciFun_def]; push_cast; rw [hbk]
    rw [show ((i : ℝ) - x) * q = ((i : ℝ) - 2) * q + 1 by
      dsimp [x]; field_simp [hq_pos.ne']; ring]
  have hfr : ∀ {t s : ℝ} {z : ℤ}, t = s + z → 0 ≤ s → s < 1 → Int.fract t = s := by
    intro t s z ht h0 h1; rw [ht, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h0, h1⟩]
  have hm_out : ∀ i ∈ ({1, 2, 4} : Finset ℕ), quadCciFun k 3 i x ∉ cciCeilRange k := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> rw [hf_val]
    · rw [Nat.cast_one, hfr (by norm_num; ring : (1 - 2) * q + 1 = (1 - q) + (0 : ℤ))
        (by linarith [hq_bounds.2]) (by linarith), mem_cciCeilRange_iff]
      rintro ⟨hlo, _⟩; linarith
    · norm_num [mem_cciCeilRange_iff]; linarith [hq_bounds.2]
    · rw [hfr (by norm_num; ring : (((4 : ℕ) : ℝ) - 2) * q + 1 = (2 * q - 1) + (2 : ℤ))
        (by linarith [hq_bounds.1]) (by linarith [hq_bounds.2]), mem_cciCeilRange_iff]
      rintro ⟨hlo, _⟩; linarith [hq_bounds.2]
  have hm_in : ∀ i ∈ ({3, 5} : Finset ℕ), quadCciFun k 3 i x ∈ cciCeilRange k := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> rw [hf_val]
    · rw [hfr (by norm_num : (((3 : ℕ) : ℝ) - 2) * q + 1 = q + (1 : ℤ))
        hq_pos.le (by linarith [hq_bounds.2]), mem_cciCeilRange_iff]
      exact ⟨by linarith [hq_bounds.1], by linarith [hq_bounds.2]⟩
    · rw [hfr (by norm_num; ring : (((5 : ℕ) : ℝ) - 2) * q + 1 = (3 * q - 1) + (2 : ℤ))
        (by linarith [hq_bounds.1]) (by linarith [hq_bounds.2]), mem_cciCeilRange_iff]
      exact ⟨by linarith [hq_bounds.1], by linarith [hq_bounds.2]⟩
  refine ⟨by omega, by omega, by omega, by omega, quadRoot_gt_one (by omega), hx_mem, ?_⟩
  rw [hact]
  have hfilt :
      (Finset.Icc 1 5).filter (fun i ↦ quadCciFun k 3 i x ∈ cciCeilRange k) = {3, 5} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨_, _⟩, hmem⟩ ↦ ?_, fun hi ↦ ⟨by rcases hi with rfl | rfl <;> omega, ?_⟩⟩
    · interval_cases i <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hmem (hm_out _ (by simp))
    · exact hm_in i (by simpa using hi)
  rw [hfilt]; norm_num

end Papers.arxiv_2302_05470
