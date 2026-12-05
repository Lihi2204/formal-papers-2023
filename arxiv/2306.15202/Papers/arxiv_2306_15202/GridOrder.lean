module

public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Snaking Linear Order on Pairs, Level Counts, and Growth Lower Bound

Formalization of the snaking linear order $\prec$ on
$(\mathbb{N} \setminus \{0, 1\}) \times (\mathbb{N} \setminus \{0, 1\})$, its bijection $g$ with
$\mathbb{N} \setminus \{0\}$, the recursive level formula counts $n_k$, and the exponential growth
domination bound from Mikhail Rybakov and Dmitry Shkatov,
*On algorithmic expressivity of finite-variable fragments of intuitionistic modal logics*
(`main.tex`, lines 319–664, `arXiv:2306.15202v1`, CC0 1.0).

## Main declarations

- **Snaking enumeration and inverse (`gridEncode`, `gridDecode`)**:
  - `gridEncode`, `gridDecode`, `gridEncode_ge_one`, `gridEncode_le_sq`, `gridDecode_bounds`,
    `gridDecode_le_of_le_sq`, `gridDecode_le_sqrt_add_two`, `gridDecode_le_add_two`,
    `gridDecode_gridEncode`, `gridEncode_gridDecode`, `gridEquiv`, `gridBoxEquiv`.
- **Snaking strict linear order and arrow path equivalence (`gridRel`, `gridStep`)**:
  - `gridRel`, `gridOrderRel`, `instIsStrictOrderGridRel`,
    `instIsStrictTotalOrderGridOrderRel`, `gridRel_trichotomous`, `gridRel_wellFounded`,
    `gridSucc`, `gridStep`, `transGen_gridStep_iff_gridRel`.
- **Level counts and exponential domination (`levelCount`, `thresholdLevel`)**:
  - `levelCount`, `two_le_levelCount`, `three_le_levelCount_of_pos`, `levelCount_succ_of_pos`,
    `levelCount_strictMono`, `thresholdLevel`, `thresholdLevel_spec`,
    `exists_levelCount_gt_mul_five_pow`.

## Source correspondence

Corresponds to `main.tex` (lines 319–664):
- Snaking order $\prec$ and arrow diagram (`lines 324–635`):
  `gridRel`, `gridOrderRel`, `gridStep`, `transGen_gridStep_iff_gridRel`.
- Enumeration $g$ of $(\mathbb{N} \setminus \{0, 1\})^2$ onto $\mathbb{N} \setminus \{0\}$
  (`lines 636–639`): `gridEncode`, `gridDecode`, `gridEquiv`, `gridBoxEquiv`.
- Level counts $n_k$ (`lines 319–324, 640–650`): `levelCount`, `two_le_levelCount`,
  `three_le_levelCount_of_pos`, `levelCount_succ_of_pos`.
- Exponential domination (`\label{lem:inequ-2}`, `lines 652–663`):
  `thresholdLevel`, `thresholdLevel_spec`, `exists_levelCount_gt_mul_five_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_15202

/-! ### Snaking enumeration and inverse -/

/-- Snaking enumeration $g(i, j)$ of pairs $(i, j)$ with $i \ge 2$ and $j \ge 2$ into
$\mathbb{N} \setminus \{0\}$ (`0` outside the domain $i \ge 2, j \ge 2$). -/
def gridEncode (i j : ℕ) : ℕ :=
  if 2 ≤ i ∧ 2 ≤ j then
    let m := max i j
    if m % 2 = 1 then
      if i = m then (m - 2) ^ 2 + (j - 1)
      else (m - 2) ^ 2 + (m - 1) + (m - i)
    else
      if j = m then (m - 2) ^ 2 + (i - 1)
      else (m - 2) ^ 2 + (m - 1) + (m - j)
  else 0

/-- Inverse of `gridEncode` on $\mathbb{N} \setminus \{0\}$ (returning `(2, 2)` at `0`). -/
def gridDecode (r : ℕ) : ℕ × ℕ :=
  if r = 0 then (2, 2)
  else
    let s := Nat.sqrt (r - 1)
    let m := s + 2
    let rem := r - s * s
    if m % 2 = 1 then
      if rem ≤ m - 1 then (m, rem + 1)
      else (2 * m - 1 - rem, m)
    else
      if rem ≤ m - 1 then (rem + 1, m)
      else (m, 2 * m - 1 - rem)

/-- Definitional unfolding lemma for `gridEncode`. -/
theorem gridEncode_def (i j : ℕ) :
    gridEncode i j =
      if 2 ≤ i ∧ 2 ≤ j then
        let m := max i j
        if m % 2 = 1 then
          if i = m then (m - 2) ^ 2 + (j - 1)
          else (m - 2) ^ 2 + (m - 1) + (m - i)
        else
          if j = m then (m - 2) ^ 2 + (i - 1)
          else (m - 2) ^ 2 + (m - 1) + (m - j)
      else 0 :=
  rfl

/-- Evaluation of `gridEncode` on pairs satisfying `2 ≤ i` and `2 ≤ j`. -/
theorem gridEncode_of_ge {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    gridEncode i j =
      let m := max i j
      if m % 2 = 1 then
        if i = m then (m - 2) ^ 2 + (j - 1)
        else (m - 2) ^ 2 + (m - 1) + (m - i)
      else
        if j = m then (m - 2) ^ 2 + (i - 1)
        else (m - 2) ^ 2 + (m - 1) + (m - j) := by
  simp [gridEncode, hi, hj]

/-- `gridEncode` evaluates to `0` when either coordinate is less than `2`. -/
theorem gridEncode_eq_zero_of_lt {i j : ℕ} (h : i < 2 ∨ j < 2) : gridEncode i j = 0 := by
  rw [gridEncode_def, ite_eq_right]
  omega

/-- Definitional unfolding lemma for `gridDecode`. -/
theorem gridDecode_def (r : ℕ) :
    gridDecode r =
      if r = 0 then (2, 2)
      else
        let s := Nat.sqrt (r - 1)
        let m := s + 2
        let rem := r - s * s
        if m % 2 = 1 then
          if rem ≤ m - 1 then (m, rem + 1)
          else (2 * m - 1 - rem, m)
        else
          if rem ≤ m - 1 then (rem + 1, m)
          else (m, 2 * m - 1 - rem) :=
  rfl

@[simp, grind =]
theorem gridDecode_zero : gridDecode 0 = (2, 2) :=
  rfl

private theorem gridEncode_shell_bounds {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    (max i j - 2) ^ 2 + 1 ≤ gridEncode i j ∧ gridEncode i j ≤ (max i j - 1) ^ 2 := by
  have hm : 2 ≤ max i j := le_trans hi (le_max_left i j)
  have him : i ≤ max i j := le_max_left i j
  have hjm : j ≤ max i j := le_max_right i j
  rw [gridEncode_of_ge hi hj]
  dsimp only
  generalize max i j = m at hm him hjm ⊢
  have hsq : (m - 1) ^ 2 = (m - 2) ^ 2 + 2 * (m - 2) + 1 := by
    have : m - 1 = (m - 2) + 1 := by omega
    rw [this]
    ring
  split_ifs with hmod hcase
  · refine ⟨by omega, ?_⟩
    rw [hsq]
    omega
  · refine ⟨by omega, ?_⟩
    rw [hsq]
    omega
  · refine ⟨by omega, ?_⟩
    rw [hsq]
    omega
  · refine ⟨by omega, ?_⟩
    rw [hsq]
    omega

/-- Every pair `(i, j)` with `2 ≤ i` and `2 ≤ j` encodes to a positive integer. -/
theorem gridEncode_ge_one {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) : 1 ≤ gridEncode i j := by
  have h := (gridEncode_shell_bounds hi hj).1
  omega

@[simp, grind =]
theorem one_le_gridEncode_iff {i j : ℕ} : 1 ≤ gridEncode i j ↔ 2 ≤ i ∧ 2 ≤ j := by
  constructor
  · intro h
    by_contra hnot
    have hlt : i < 2 ∨ j < 2 := by omega
    rw [gridEncode_eq_zero_of_lt hlt] at h
    omega
  · rintro ⟨hi, hj⟩
    exact gridEncode_ge_one hi hj

/-- Pairs `(i, j)` with `2 ≤ i ≤ n` and `2 ≤ j ≤ n` encode into `{1, ..., (n - 1)^2}`. -/
theorem gridEncode_le_sq {i j n : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (him : i ≤ n) (hjm : j ≤ n) :
    gridEncode i j ≤ (n - 1) ^ 2 := by
  have hshell := (gridEncode_shell_bounds hi hj).2
  have hmax : max i j - 1 ≤ n - 1 := Nat.sub_le_sub_right (max_le him hjm) 1
  exact le_trans hshell (Nat.pow_le_pow_left hmax 2)

private theorem decode_rem_bounds {r : ℕ} (hr : 1 ≤ r) :
    Nat.sqrt (r - 1) * Nat.sqrt (r - 1) + 1 ≤ r ∧
      r ≤ Nat.sqrt (r - 1) * Nat.sqrt (r - 1) + (2 * Nat.sqrt (r - 1) + 1) := by
  have h1 : Nat.sqrt (r - 1) * Nat.sqrt (r - 1) ≤ r - 1 := Nat.sqrt_le (r - 1)
  have h2 : r - 1 < (Nat.sqrt (r - 1) + 1) * (Nat.sqrt (r - 1) + 1) := Nat.lt_succ_sqrt (r - 1)
  have h3 :
      (Nat.sqrt (r - 1) + 1) * (Nat.sqrt (r - 1) + 1) =
        Nat.sqrt (r - 1) * Nat.sqrt (r - 1) + (2 * Nat.sqrt (r - 1) + 1) := by
    ring
  omega

/-- Every positive integer `r ≥ 1` decodes to a pair with both coordinates at least `2`. -/
theorem gridDecode_bounds {r : ℕ} (hr : 1 ≤ r) :
    2 ≤ (gridDecode r).1 ∧ 2 ≤ (gridDecode r).2 := by
  have hr0 : r ≠ 0 := by omega
  have hbounds := decode_rem_bounds hr
  rw [gridDecode_def, ite_eq_right hr0]
  dsimp only
  generalize Nat.sqrt (r - 1) = s at hbounds ⊢
  split_ifs <;> refine ⟨by omega, by omega⟩

/-- Every natural number `r` decodes to a pair with both coordinates at least `2`. -/
theorem gridDecode_bounds_all (r : ℕ) :
    2 ≤ (gridDecode r).1 ∧ 2 ≤ (gridDecode r).2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · decide
  · exact gridDecode_bounds hr

/-- If `1 ≤ r ≤ (n - 1)^2` with `2 ≤ n`, then both coordinates of `gridDecode r` are at most
`n`. -/
theorem gridDecode_le_of_le_sq {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) (hrn : r ≤ (n - 1) ^ 2) :
    (gridDecode r).1 ≤ n ∧ (gridDecode r).2 ≤ n := by
  have hr0 : r ≠ 0 := by omega
  have hbounds := decode_rem_bounds hr
  have hs_le : Nat.sqrt (r - 1) * Nat.sqrt (r - 1) ≤ r - 1 := Nat.sqrt_le (r - 1)
  have hs_lt : Nat.sqrt (r - 1) < n - 1 := by
    by_contra hge
    have hle : n - 1 ≤ Nat.sqrt (r - 1) := by omega
    have hpow : (n - 1) ^ 2 ≤ Nat.sqrt (r - 1) ^ 2 := Nat.pow_le_pow_left hle 2
    rw [Nat.pow_two, Nat.pow_two] at hpow
    rw [Nat.pow_two] at hrn
    omega
  have hm_le : Nat.sqrt (r - 1) + 2 ≤ n := by
    have h1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
    rw [← Nat.sub_add_cancel h1]
    exact Nat.add_le_add_right hs_lt 1
  rw [gridDecode_def, ite_eq_right hr0]
  dsimp only
  generalize Nat.sqrt (r - 1) = s at hbounds hm_le
  split_ifs <;> exact ⟨by omega, by omega⟩

/-- Both coordinates of `gridDecode r` are bounded above by `Nat.sqrt r + 2`. -/
theorem gridDecode_le_sqrt_add_two (r : ℕ) :
    (gridDecode r).1 ≤ Nat.sqrt r + 2 ∧ (gridDecode r).2 ≤ Nat.sqrt r + 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · decide
  · have hr0 : r ≠ 0 := by omega
    have hbounds := decode_rem_bounds hr
    have hs_le : Nat.sqrt (r - 1) ≤ Nat.sqrt r := Nat.sqrt_le_sqrt (Nat.sub_le r 1)
    rw [gridDecode_def, ite_eq_right hr0]
    dsimp only
    generalize Nat.sqrt (r - 1) = s at hbounds hs_le ⊢
    split_ifs <;> exact ⟨by omega, by omega⟩

/-- Both coordinates of `gridDecode r` are bounded above by `r + 2`. -/
theorem gridDecode_le_add_two (r : ℕ) :
    (gridDecode r).1 ≤ r + 2 ∧ (gridDecode r).2 ≤ r + 2 := by
  have h := gridDecode_le_sqrt_add_two r
  have hsqrt : Nat.sqrt r ≤ r := Nat.sqrt_le_self r
  exact ⟨le_trans h.1 (Nat.add_le_add_right hsqrt 2), le_trans h.2 (Nat.add_le_add_right hsqrt 2)⟩

/-- Left inverse: `gridDecode` recovers `(i, j)` from `gridEncode i j` when `2 ≤ i` and
`2 ≤ j`. -/
theorem gridDecode_gridEncode {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    gridDecode (gridEncode i j) = (i, j) := by
  have hm : 2 ≤ max i j := le_trans hi (le_max_left i j)
  have him : i ≤ max i j := le_max_left i j
  have hjm : j ≤ max i j := le_max_right i j
  have hij_eq : i = max i j ∨ j = max i j :=
    (le_total i j).elim (fun h ↦ Or.inr (max_eq_right h).symm)
      (fun h ↦ Or.inl (max_eq_left h).symm)
  have hshell := gridEncode_shell_bounds hi hj
  have hr : 1 ≤ gridEncode i j := gridEncode_ge_one hi hj
  have hr_def := gridEncode_of_ge hi hj
  set r := gridEncode i j
  have hr0 : r ≠ 0 := by omega
  generalize max i j = m at hm him hjm hij_eq hshell hr_def
  have hs_eq : Nat.sqrt (r - 1) = m - 2 := by
    symm
    rw [Nat.eq_sqrt]
    have hm1 : ((m - 2) + 1) * ((m - 2) + 1) = (m - 1) ^ 2 := by
      have : (m - 2) + 1 = m - 1 := by omega
      rw [this, Nat.pow_two]
    have hm2 : (m - 2) * (m - 2) = (m - 2) ^ 2 := (Nat.pow_two (m - 2)).symm
    omega
  rw [gridDecode_def, ite_eq_right hr0]
  dsimp only
  rw [hs_eq]
  have hm2 : m - 2 + 2 = m := by omega
  have hsq : (m - 2) * (m - 2) = (m - 2) ^ 2 := (Nat.pow_two (m - 2)).symm
  rw [hm2, hsq]
  dsimp only at hr_def
  rcases eq_or_ne (m % 2) 1 with hmod | hmod
  · rw [ite_eq_left hmod] at hr_def ⊢
    rcases eq_or_ne i m with him_eq | hne
    · rw [ite_eq_left him_eq] at hr_def
      have hrem : r - (m - 2) ^ 2 = j - 1 := by omega
      rw [hrem, ite_eq_left (by omega)]
      ext <;> dsimp only <;> omega
    · have hj_eq : j = m := hij_eq.resolve_left hne
      rw [ite_eq_right hne] at hr_def
      have hrem : r - (m - 2) ^ 2 = (m - 1) + (m - i) := by omega
      have hnotle : ¬ r - (m - 2) ^ 2 ≤ m - 1 := by omega
      rw [ite_eq_right hnotle]
      ext <;> dsimp only <;> omega
  · rw [ite_eq_right hmod] at hr_def ⊢
    rcases eq_or_ne j m with hjm_eq | hne
    · rw [ite_eq_left hjm_eq] at hr_def
      have hrem : r - (m - 2) ^ 2 = i - 1 := by omega
      rw [hrem, ite_eq_left (by omega)]
      ext <;> dsimp only <;> omega
    · have hi_eq : i = m := hij_eq.resolve_right hne
      rw [ite_eq_right hne] at hr_def
      have hrem : r - (m - 2) ^ 2 = (m - 1) + (m - j) := by omega
      have hnotle : ¬ r - (m - 2) ^ 2 ≤ m - 1 := by omega
      rw [ite_eq_right hnotle]
      ext <;> dsimp only <;> omega

/-- Right inverse: `gridEncode` recovers `r` from `gridDecode r` whenever `1 ≤ r`. -/
theorem gridEncode_gridDecode {r : ℕ} (hr : 1 ≤ r) :
    gridEncode (gridDecode r).1 (gridDecode r).2 = r := by
  have hr0 : r ≠ 0 := by omega
  have hbounds := decode_rem_bounds hr
  have hdec := gridDecode_def r
  rw [ite_eq_right hr0] at hdec
  dsimp only at hdec
  generalize Nat.sqrt (r - 1) = s at hbounds hdec
  set m := s + 2
  set rem := r - s * s
  have hm : 2 ≤ m := by omega
  have hrem_lo : 1 ≤ rem := by omega
  have hrem_hi : rem ≤ 2 * m - 3 := by omega
  have hs_eq : m - 2 = s := by omega
  have hsq : s ^ 2 = s * s := Nat.pow_two s
  rcases eq_or_ne (m % 2) 1 with hmod | hmod
  · rw [ite_eq_left hmod] at hdec
    by_cases hle : rem ≤ m - 1
    · rw [ite_eq_left hle] at hdec
      rw [hdec]
      dsimp only
      rw [gridEncode_of_ge hm (by omega)]
      have hmax : max m (rem + 1) = m := max_eq_left (by omega)
      dsimp only
      rw [hmax, ite_eq_left hmod, ite_eq_left rfl, hs_eq, hsq]
      omega
    · rw [ite_eq_right hle] at hdec
      rw [hdec]
      dsimp only
      rw [gridEncode_of_ge (by omega) hm]
      have hlt : 2 * m - 1 - rem < m := by omega
      have hmax : max (2 * m - 1 - rem) m = m := max_eq_right (le_of_lt hlt)
      dsimp only
      rw [hmax, ite_eq_left hmod, ite_eq_right (ne_of_lt hlt), hs_eq, hsq]
      omega
  · rw [ite_eq_right hmod] at hdec
    by_cases hle : rem ≤ m - 1
    · rw [ite_eq_left hle] at hdec
      rw [hdec]
      dsimp only
      rw [gridEncode_of_ge (by omega) hm]
      have hmax : max (rem + 1) m = m := max_eq_right (by omega)
      dsimp only
      rw [hmax, ite_eq_right hmod, ite_eq_left rfl, hs_eq, hsq]
      omega
    · rw [ite_eq_right hle] at hdec
      rw [hdec]
      dsimp only
      rw [gridEncode_of_ge hm (by omega)]
      have hlt : 2 * m - 1 - rem < m := by omega
      have hmax : max m (2 * m - 1 - rem) = m := max_eq_left (le_of_lt hlt)
      dsimp only
      rw [hmax, ite_eq_right hmod, ite_eq_right (ne_of_lt hlt), hs_eq, hsq]
      omega

/-- Injectivity of `gridEncode` on pairs `(i, j)` with `2 ≤ i` and `2 ≤ j`. -/
theorem gridEncode_eq_iff {i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : 2 ≤ i₁) (hj₁ : 2 ≤ j₁) (hi₂ : 2 ≤ i₂) (hj₂ : 2 ≤ j₂) :
    gridEncode i₁ j₁ = gridEncode i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    have hd := congrArg gridDecode h
    rw [gridDecode_gridEncode hi₁ hj₁, gridDecode_gridEncode hi₂ hj₂] at hd
    exact Prod.ext_iff.mp hd
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Bijection $g$ between $(\mathbb{N} \setminus \{0, 1\})^2$ and $\mathbb{N} \setminus \{0\}$. -/
def gridEquiv : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2} ≃ {r : ℕ // 1 ≤ r} where
  toFun p := ⟨gridEncode p.1.1 p.1.2, gridEncode_ge_one p.2.1 p.2.2⟩
  invFun r := ⟨gridDecode r.1, gridDecode_bounds r.2⟩
  left_inv p := Subtype.ext (gridDecode_gridEncode p.2.1 p.2.2)
  right_inv r := Subtype.ext (gridEncode_gridDecode r.2)

@[simp, grind =]
theorem gridEquiv_apply (p : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2}) :
    (gridEquiv p).1 = gridEncode p.1.1 p.1.2 :=
  rfl

@[simp, grind =]
theorem gridEquiv_symm_apply (r : {r : ℕ // 1 ≤ r}) :
    (gridEquiv.symm r).1 = gridDecode r.1 :=
  rfl

/-- Restriction of the snaking bijection to `{2, ..., n}^2 ≃ {1, ..., (n - 1)^2}` for `n ≥ 2`. -/
def gridBoxEquiv (n : ℕ) (hn : 2 ≤ n) :
    {p : ℕ × ℕ // 2 ≤ p.1 ∧ p.1 ≤ n ∧ 2 ≤ p.2 ∧ p.2 ≤ n} ≃
      {r : ℕ // 1 ≤ r ∧ r ≤ (n - 1) ^ 2} where
  toFun p :=
    ⟨gridEncode p.1.1 p.1.2,
      gridEncode_ge_one p.2.1 p.2.2.2.1,
      gridEncode_le_sq p.2.1 p.2.2.2.1 p.2.2.1 p.2.2.2.2⟩
  invFun r :=
    ⟨gridDecode r.1,
      (gridDecode_bounds r.2.1).1,
      (gridDecode_le_of_le_sq r.2.1 hn r.2.2).1,
      (gridDecode_bounds r.2.1).2,
      (gridDecode_le_of_le_sq r.2.1 hn r.2.2).2⟩
  left_inv p := Subtype.ext (gridDecode_gridEncode p.2.1 p.2.2.2.1)
  right_inv r := Subtype.ext (gridEncode_gridDecode r.2.1)

@[simp, grind =]
theorem gridBoxEquiv_apply (n : ℕ) (hn : 2 ≤ n)
    (p : {p : ℕ × ℕ // 2 ≤ p.1 ∧ p.1 ≤ n ∧ 2 ≤ p.2 ∧ p.2 ≤ n}) :
    (gridBoxEquiv n hn p).1 = gridEncode p.1.1 p.1.2 :=
  rfl

@[simp, grind =]
theorem gridBoxEquiv_symm_apply (n : ℕ) (hn : 2 ≤ n)
    (r : {r : ℕ // 1 ≤ r ∧ r ≤ (n - 1) ^ 2}) :
    ((gridBoxEquiv n hn).symm r).1 = gridDecode r.1 :=
  rfl

/-! ### Concrete checks -/

/-- Concrete check: `gridEncode 2 2 = 1`. -/
theorem gridEncode_two_two : gridEncode 2 2 = 1 := rfl

/-- Concrete check: `gridEncode 3 2 = 2`. -/
theorem gridEncode_three_two : gridEncode 3 2 = 2 := rfl

/-- Concrete check: `gridEncode 3 3 = 3`. -/
theorem gridEncode_three_three : gridEncode 3 3 = 3 := rfl

/-- Concrete check: `gridEncode 2 3 = 4`. -/
theorem gridEncode_two_three : gridEncode 2 3 = 4 := rfl

/-- Concrete check: `gridEncode 2 4 = 5`. -/
theorem gridEncode_two_four : gridEncode 2 4 = 5 := rfl

/-- Concrete check: `gridEncode 3 4 = 6`. -/
theorem gridEncode_three_four : gridEncode 3 4 = 6 := rfl

/-- Concrete check: `gridEncode 4 4 = 7`. -/
theorem gridEncode_four_four : gridEncode 4 4 = 7 := rfl

/-- Concrete check: `gridEncode 4 3 = 8`. -/
theorem gridEncode_four_three : gridEncode 4 3 = 8 := rfl

/-- Concrete check: `gridEncode 4 2 = 9`. -/
theorem gridEncode_four_two : gridEncode 4 2 = 9 := rfl

/-- Concrete check: `gridEncode 5 2 = 10`. -/
theorem gridEncode_five_two : gridEncode 5 2 = 10 := rfl

/-- Concrete check: `gridDecode 1 = (2, 2)`. -/
theorem gridDecode_one : gridDecode 1 = (2, 2) := rfl

/-- Concrete check: `gridDecode 2 = (3, 2)`. -/
theorem gridDecode_two : gridDecode 2 = (3, 2) := rfl

/-- Concrete check: `gridDecode 3 = (3, 3)`. -/
theorem gridDecode_three : gridDecode 3 = (3, 3) := by
  have h := gridDecode_gridEncode (i := 3) (j := 3) (by decide) (by decide)
  rwa [gridEncode_three_three] at h

/-- Concrete check: `gridDecode 4 = (2, 3)`. -/
theorem gridDecode_four : gridDecode 4 = (2, 3) := by
  have h := gridDecode_gridEncode (i := 2) (j := 3) (by decide) (by decide)
  rwa [gridEncode_two_three] at h

/-- Concrete check: `gridDecode 5 = (2, 4)`. -/
theorem gridDecode_five : gridDecode 5 = (2, 4) := by
  have h := gridDecode_gridEncode (i := 2) (j := 4) (by decide) (by decide)
  rwa [gridEncode_two_four] at h

/-- Concrete check: `gridDecode 9 = (4, 2)`. -/
theorem gridDecode_nine : gridDecode 9 = (4, 2) := by
  have h := gridDecode_gridEncode (i := 4) (j := 2) (by decide) (by decide)
  rwa [gridEncode_four_two] at h

/-- Concrete check: `gridDecode 10 = (5, 2)`. -/
theorem gridDecode_ten : gridDecode 10 = (5, 2) := by
  have h := gridDecode_gridEncode (i := 5) (j := 2) (by decide) (by decide)
  rwa [gridEncode_five_two] at h

/-! ### Snaking strict linear order and arrow path equivalence -/

/-- Strict snaking linear order $\prec$ on $(\mathbb{N} \setminus \{0, 1\})^2$, lifted to
`ℕ × ℕ` by requiring both coordinates of both pairs to be at least `2`. -/
def gridRel (p q : ℕ × ℕ) : Prop :=
  2 ≤ p.1 ∧ 2 ≤ p.2 ∧ 2 ≤ q.1 ∧ 2 ≤ q.2 ∧ gridEncode p.1 p.2 < gridEncode q.1 q.2

/-- Definitional unfolding lemma for `gridRel`. -/
theorem gridRel_def (p q : ℕ × ℕ) :
    gridRel p q ↔
      2 ≤ p.1 ∧ 2 ≤ p.2 ∧ 2 ≤ q.1 ∧ 2 ≤ q.2 ∧ gridEncode p.1 p.2 < gridEncode q.1 q.2 :=
  Iff.rfl

/-- Decidability of `gridRel`. -/
instance instDecidableRelGridRel : DecidableRel gridRel :=
  fun p q ↦ inferInstanceAs (Decidable (2 ≤ p.1 ∧ 2 ≤ p.2 ∧ 2 ≤ q.1 ∧ 2 ≤ q.2 ∧
    gridEncode p.1 p.2 < gridEncode q.1 q.2))

/-- Simplification of `gridRel` when both pairs satisfy the coordinate lower bound `2`. -/
theorem gridRel_iff_of_ge {p q : ℕ × ℕ} (hp1 : 2 ≤ p.1) (hp2 : 2 ≤ p.2)
    (hq1 : 2 ≤ q.1) (hq2 : 2 ≤ q.2) :
    gridRel p q ↔ gridEncode p.1 p.2 < gridEncode q.1 q.2 := by
  simp [gridRel, hp1, hp2, hq1, hq2]

/-- `gridRel` is a strict partial order on `ℕ × ℕ`. -/
instance instIsStrictOrderGridRel : IsStrictOrder (ℕ × ℕ) gridRel where
  irrefl _ h := Nat.lt_irrefl _ h.2.2.2.2
  trans _ _ _ hpq hqr :=
    ⟨hpq.1, hpq.2.1, hqr.2.2.1, hqr.2.2.2.1, Nat.lt_trans hpq.2.2.2.2 hqr.2.2.2.2⟩

/-- Trichotomy of `gridRel` on pairs with both coordinates at least `2`. -/
theorem gridRel_trichotomous {p q : ℕ × ℕ} (hp : 2 ≤ p.1 ∧ 2 ≤ p.2) (hq : 2 ≤ q.1 ∧ 2 ≤ q.2) :
    gridRel p q ∨ p = q ∨ gridRel q p := by
  rcases Nat.lt_trichotomy (gridEncode p.1 p.2) (gridEncode q.1 q.2) with h | h | h
  · exact Or.inl ⟨hp.1, hp.2, hq.1, hq.2, h⟩
  · right; left
    have hpair := (gridEncode_eq_iff hp.1 hp.2 hq.1 hq.2).mp h
    exact Prod.ext hpair.1 hpair.2
  · exact Or.inr (Or.inr ⟨hq.1, hq.2, hp.1, hp.2, h⟩)

/-- `gridRel` is well-founded on `ℕ × ℕ`. -/
theorem gridRel_wellFounded : WellFounded gridRel :=
  Subrelation.wf (fun h ↦ h.2.2.2.2)
    (InvImage.wf (fun p : ℕ × ℕ ↦ gridEncode p.1 p.2) Nat.lt_wfRel.wf)

/-- Restriction of `gridRel` to the domain `{p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2}`. -/
def gridOrderRel (p q : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2}) : Prop :=
  gridRel p.1 q.1

@[simp, grind =]
theorem gridOrderRel_iff (p q : {p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2}) :
    gridOrderRel p q ↔ gridEncode p.1.1 p.1.2 < gridEncode q.1.1 q.1.2 := by
  simp [gridOrderRel, gridRel, p.2.1, p.2.2, q.2.1, q.2.2]

/-- `gridOrderRel` is a strict linear order on `{p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2}`. -/
instance instIsStrictTotalOrderGridOrderRel :
    IsStrictTotalOrder {p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2} gridOrderRel where
  irrefl p h := Nat.lt_irrefl _ ((gridOrderRel_iff p p).mp h)
  trans p q r hpq hqr := (gridOrderRel_iff p r).mpr
    (Nat.lt_trans ((gridOrderRel_iff p q).mp hpq) ((gridOrderRel_iff q r).mp hqr))
  trichotomous p q h1 h2 := by
    rcases gridRel_trichotomous p.2 q.2 with h | h | h
    · exact absurd h h1
    · exact Subtype.ext h
    · exact absurd h h2

/-- Induced `gridRel` is a strict linear order on `{p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2}`. -/
instance instIsStrictTotalOrderGridRelSubtype :
    IsStrictTotalOrder {p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2} (fun p q ↦ gridRel p.1 q.1) where
  irrefl _ h := Nat.lt_irrefl _ h.2.2.2.2
  trans _ _ _ hpq hqr :=
    ⟨hpq.1, hpq.2.1, hqr.2.2.1, hqr.2.2.2.1, Nat.lt_trans hpq.2.2.2.2 hqr.2.2.2.2⟩
  trichotomous p q h1 h2 := by
    rcases gridRel_trichotomous p.2 q.2 with h | h | h
    · exact absurd h h1
    · exact Subtype.ext h
    · exact absurd h h2

/-- `gridOrderRel` is well-founded on `{p : ℕ × ℕ // 2 ≤ p.1 ∧ 2 ≤ p.2}`. -/
theorem gridOrderRel_wellFounded : WellFounded gridOrderRel :=
  InvImage.wf Subtype.val gridRel_wellFounded

/-- Immediate successor along the snaking arrows on $(\mathbb{N} \setminus \{0, 1\})^2$. -/
def gridSucc (p : ℕ × ℕ) : ℕ × ℕ :=
  let m := max p.1 p.2
  if m % 2 = 1 then
    if p.1 = m ∧ p.2 < m then (m, p.2 + 1)
    else if 2 < p.1 then (p.1 - 1, m)
    else (2, m + 1)
  else
    if p.2 = m ∧ p.1 < m then (p.1 + 1, m)
    else if 2 < p.2 then (m, p.2 - 1)
    else (m + 1, 2)

/-- Definitional unfolding lemma for `gridSucc`. -/
theorem gridSucc_def (p : ℕ × ℕ) :
    gridSucc p =
      let m := max p.1 p.2
      if m % 2 = 1 then
        if p.1 = m ∧ p.2 < m then (m, p.2 + 1)
        else if 2 < p.1 then (p.1 - 1, m)
        else (2, m + 1)
      else
        if p.2 = m ∧ p.1 < m then (p.1 + 1, m)
        else if 2 < p.2 then (m, p.2 - 1)
        else (m + 1, 2) :=
  rfl

/-- `gridSucc` stays in the domain `{p // 2 ≤ p.1 ∧ 2 ≤ p.2}`. -/
theorem gridSucc_bounds {p : ℕ × ℕ} (hp1 : 2 ≤ p.1) (hp2 : 2 ≤ p.2) :
    2 ≤ (gridSucc p).1 ∧ 2 ≤ (gridSucc p).2 := by
  have hm : 2 ≤ max p.1 p.2 := le_trans hp1 (le_max_left p.1 p.2)
  rw [gridSucc_def]
  dsimp only
  generalize max p.1 p.2 = m at hm ⊢
  split_ifs <;> exact ⟨by omega, by omega⟩

/-- `gridSucc` increases `gridEncode` by exactly `1`. -/
theorem gridEncode_gridSucc {p : ℕ × ℕ} (hp1 : 2 ≤ p.1) (hp2 : 2 ≤ p.2) :
    gridEncode (gridSucc p).1 (gridSucc p).2 = gridEncode p.1 p.2 + 1 := by
  have hs := gridSucc_bounds hp1 hp2
  have hm : 2 ≤ max p.1 p.2 := le_trans hp1 (le_max_left p.1 p.2)
  have hp1m : p.1 ≤ max p.1 p.2 := le_max_left p.1 p.2
  have hp2m : p.2 ≤ max p.1 p.2 := le_max_right p.1 p.2
  have hij_eq : p.1 = max p.1 p.2 ∨ p.2 = max p.1 p.2 := (le_total p.1 p.2).elim
    (fun h ↦ Or.inr (max_eq_right h).symm) (fun h ↦ Or.inl (max_eq_left h).symm)
  rw [gridEncode_of_ge hs.1 hs.2, gridEncode_of_ge hp1 hp2, gridSucc_def]
  dsimp only
  generalize max p.1 p.2 = m at hm hp1m hp2m hij_eq
  have hm1_sq : (m - 1) ^ 2 = (m - 2) ^ 2 + 2 * (m - 2) + 1 := by
    have : m - 1 = (m - 2) + 1 := by omega
    rw [this]
    ring
  rcases eq_or_ne (m % 2) 1 with hmod | hmod
  · rw [ite_eq_left hmod, ite_eq_left hmod]
    by_cases h1 : p.1 = m ∧ p.2 < m
    · rw [ite_eq_left h1]
      dsimp only
      have hmax : max m (p.2 + 1) = m := max_eq_left (by omega)
      rw [hmax, ite_eq_left hmod, ite_eq_left rfl, ite_eq_left h1.1]
      omega
    · rw [ite_eq_right h1]
      have hp2_eq : p.2 = m := by omega
      by_cases h2 : 2 < p.1
      · rw [ite_eq_left h2]
        dsimp only
        have hmax : max (p.1 - 1) m = m := max_eq_right (by omega)
        rw [hmax, ite_eq_left hmod]
        by_cases hp1_eq : p.1 = m
        · have hne_sub : p.1 - 1 ≠ m := by omega
          rw [ite_eq_right hne_sub, ite_eq_left hp1_eq]
          omega
        · have hne_sub : p.1 - 1 ≠ m := by omega
          rw [ite_eq_right hne_sub, ite_eq_right hp1_eq]
          omega
      · rw [ite_eq_right h2]
        dsimp only
        have hp1_eq : p.1 = 2 := by omega
        have hp1_ne : p.1 ≠ m := by omega
        have hmax : max 2 (m + 1) = m + 1 := max_eq_right (by omega)
        have hmod_succ : (m + 1) % 2 ≠ 1 := by omega
        have hne_m1 : m + 1 ≠ 2 := by omega
        rw [hmax, ite_eq_right hmod_succ, ite_eq_left rfl, ite_eq_right hp1_ne]
        have hm1_sub : m + 1 - 2 = m - 1 := by omega
        rw [hm1_sub, hm1_sq]
        omega
  · rw [ite_eq_right hmod, ite_eq_right hmod]
    by_cases h1 : p.2 = m ∧ p.1 < m
    · rw [ite_eq_left h1]
      dsimp only
      have hmax : max (p.1 + 1) m = m := max_eq_right (by omega)
      rw [hmax, ite_eq_right hmod, ite_eq_left rfl, ite_eq_left h1.1]
      omega
    · rw [ite_eq_right h1]
      have hp1_eq : p.1 = m := by omega
      by_cases h2 : 2 < p.2
      · rw [ite_eq_left h2]
        dsimp only
        have hmax : max m (p.2 - 1) = m := max_eq_left (by omega)
        rw [hmax, ite_eq_right hmod]
        by_cases hp2_eq : p.2 = m
        · have hne_sub : p.2 - 1 ≠ m := by omega
          rw [ite_eq_right hne_sub, ite_eq_left hp2_eq]
          omega
        · have hne_sub : p.2 - 1 ≠ m := by omega
          rw [ite_eq_right hne_sub, ite_eq_right hp2_eq]
          omega
      · rw [ite_eq_right h2]
        dsimp only
        have hp2_eq : p.2 = 2 := by omega
        have hmax : max (m + 1) 2 = m + 1 := max_eq_left (by omega)
        have hmod_succ : (m + 1) % 2 = 1 := by omega
        rw [hmax, ite_eq_left hmod_succ, ite_eq_left rfl]
        by_cases hp2_m : p.2 = m
        · rw [ite_eq_left hp2_m]
          have hm2 : m = 2 := by omega
          rw [hm2]
          omega
        · rw [ite_eq_right hp2_m]
          have hm1_sub : m + 1 - 2 = m - 1 := by omega
          rw [hm1_sub, hm1_sq]
          omega

/-- `gridSucc p` agrees with `gridDecode (gridEncode p.1 p.2 + 1)`. -/
theorem gridSucc_eq_gridDecode {p : ℕ × ℕ} (hp1 : 2 ≤ p.1) (hp2 : 2 ≤ p.2) :
    gridSucc p = gridDecode (gridEncode p.1 p.2 + 1) := by
  have hs := gridSucc_bounds hp1 hp2
  rw [← gridEncode_gridSucc hp1 hp2]
  exact (gridDecode_gridEncode hs.1 hs.2).symm

/-- Single directed arrow $p \to q$ in the snaking diagram on
$(\mathbb{N} \setminus \{0, 1\})^2$. -/
def gridStep (p q : ℕ × ℕ) : Prop :=
  2 ≤ p.1 ∧ 2 ≤ p.2 ∧ q = gridSucc p

/-- Definitional unfolding lemma for `gridStep`. -/
theorem gridStep_def (p q : ℕ × ℕ) :
    gridStep p q ↔ 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ q = gridSucc p :=
  Iff.rfl

/-- `gridStep p q` holds iff `p, q` are in the domain and `gridEncode q = gridEncode p + 1`. -/
theorem gridStep_iff_gridEncode_succ {p q : ℕ × ℕ} :
    gridStep p q ↔
      2 ≤ p.1 ∧ 2 ≤ p.2 ∧ 2 ≤ q.1 ∧ 2 ≤ q.2 ∧ gridEncode q.1 q.2 = gridEncode p.1 p.2 + 1 := by
  constructor
  · rintro ⟨hp1, hp2, rfl⟩
    have hs := gridSucc_bounds hp1 hp2
    exact ⟨hp1, hp2, hs.1, hs.2, gridEncode_gridSucc hp1 hp2⟩
  · rintro ⟨hp1, hp2, hq1, hq2, henc⟩
    refine ⟨hp1, hp2, ?_⟩
    have hs := gridSucc_bounds hp1 hp2
    have hpair := (gridEncode_eq_iff hq1 hq2 hs.1 hs.2).mp
      (by rw [henc, gridEncode_gridSucc hp1 hp2])
    exact Prod.ext hpair.1 hpair.2

private theorem transGen_gridStep_of_diff {d : ℕ} :
    ∀ {p q : ℕ × ℕ}, 2 ≤ p.1 → 2 ≤ p.2 → 2 ≤ q.1 → 2 ≤ q.2 →
      gridEncode q.1 q.2 = gridEncode p.1 p.2 + (d + 1) → Relation.TransGen gridStep p q := by
  induction d with
  | zero =>
    intro p q hp1 hp2 hq1 hq2 hdiff
    exact Relation.TransGen.single (gridStep_iff_gridEncode_succ.mpr ⟨hp1, hp2, hq1, hq2, hdiff⟩)
  | succ d ih =>
    intro p q hp1 hp2 hq1 hq2 hdiff
    set p' := gridSucc p
    have hs := gridSucc_bounds hp1 hp2
    have hstep : gridStep p p' := ⟨hp1, hp2, rfl⟩
    have hdiff' : gridEncode q.1 q.2 = gridEncode p'.1 p'.2 + (d + 1) := by
      rw [gridEncode_gridSucc hp1 hp2]
      omega
    exact Relation.TransGen.head hstep (ih hs.1 hs.2 hq1 hq2 hdiff')

/-- Path-along-arrows equivalence: there is a directed path of one or more `gridStep` arrows
from `p` to `q` if and only if `gridRel p q`. -/
theorem transGen_gridStep_iff_gridRel {p q : ℕ × ℕ} :
    Relation.TransGen gridStep p q ↔ gridRel p q := by
  constructor
  · intro h
    induction h with
    | single hstep =>
      rcases gridStep_iff_gridEncode_succ.mp hstep with ⟨hp1, hp2, hq1, hq2, henc⟩
      exact ⟨hp1, hp2, hq1, hq2, by omega⟩
    | @tail b c _ hstep ih =>
      rcases gridStep_iff_gridEncode_succ.mp hstep with ⟨_, _, hc1, hc2, henc⟩
      exact ⟨ih.1, ih.2.1, hc1, hc2, Nat.lt_trans ih.2.2.2.2 (by omega)⟩
  · rintro ⟨hp1, hp2, hq1, hq2, hlt⟩
    obtain ⟨d, hd⟩ : ∃ d, gridEncode q.1 q.2 = gridEncode p.1 p.2 + (d + 1) :=
      ⟨gridEncode q.1 q.2 - gridEncode p.1 p.2 - 1, by omega⟩
    exact transGen_gridStep_of_diff hp1 hp2 hq1 hq2 hd

/-! ### Level counts and Lemma `lem:inequ-2` -/

/-- Number `n_k` of formulas `A_i^k` (and `B_i^k`) at level `k`: `n_0 = 2`, `n_1 = 3`, and
`n_{k + 1} = (n_k - 1)^2` for `k ≥ 1`. -/
def levelCount : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | k + 2 => (levelCount (k + 1) - 1) ^ 2

@[simp, grind =]
theorem levelCount_zero : levelCount 0 = 2 :=
  rfl

@[simp, grind =]
theorem levelCount_one : levelCount 1 = 3 :=
  rfl

/-- Concrete check: `levelCount 2 = 4`. -/
theorem levelCount_two : levelCount 2 = 4 := rfl

/-- Concrete check: `levelCount 3 = 9`. -/
theorem levelCount_three : levelCount 3 = 9 := rfl

/-- Concrete check: `levelCount 4 = 64`. -/
theorem levelCount_four : levelCount 4 = 64 := rfl

/-- Recurrence equation for `levelCount` at `k + 2`. -/
theorem levelCount_add_two (k : ℕ) : levelCount (k + 2) = (levelCount (k + 1) - 1) ^ 2 :=
  rfl

/-- Recurrence equation for `levelCount (k + 1)` whenever `0 < k`. -/
theorem levelCount_succ_of_pos {k : ℕ} (hk : 0 < k) :
    levelCount (k + 1) = (levelCount k - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rfl

/-- For every `k ≥ 1`, `3 ≤ levelCount k`. -/
theorem three_le_levelCount_of_pos {k : ℕ} (hk : 0 < k) : 3 ≤ levelCount k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction m with
  | zero => decide
  | succ m ih =>
    rw [levelCount_add_two]
    have hbase : 3 ≤ levelCount (m + 1) := ih (Nat.succ_pos m)
    have hsub : 2 ≤ levelCount (m + 1) - 1 := by omega
    have hsq : 4 ≤ (levelCount (m + 1) - 1) ^ 2 := by nlinarith
    omega

/-- For every `k : ℕ`, `2 ≤ levelCount k`. -/
theorem two_le_levelCount (k : ℕ) : 2 ≤ levelCount k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · exact le_trans (by decide : 2 ≤ 3) (three_le_levelCount_of_pos hk)

/-- `levelCount` is strictly increasing: `levelCount k < levelCount (k + 1)` for all `k`. -/
theorem levelCount_lt_succ (k : ℕ) : levelCount k < levelCount (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · rw [levelCount_succ_of_pos hk]
    have h3 : 3 ≤ levelCount k := three_le_levelCount_of_pos hk
    obtain ⟨t, ht⟩ : ∃ t, levelCount k = t + 1 := ⟨levelCount k - 1, by omega⟩
    rw [ht]
    simp only [Nat.add_sub_cancel]
    have ht2 : 2 ≤ t := by omega
    nlinarith

/-- `levelCount` is strictly monotone on `ℕ`. -/
theorem levelCount_strictMono : StrictMono levelCount :=
  strictMono_nat_of_lt_succ levelCount_lt_succ

/-- Explicit threshold level $k_0(l_0) = \lfloor \log_5 l_0 \rfloor + 6$ beyond which
`levelCount k` strictly exceeds `l₀ * 5 ^ k`. -/
def thresholdLevel (l₀ : ℕ) : ℕ :=
  Nat.log 5 l₀ + 6

/-- Definitional unfolding lemma for `thresholdLevel`. -/
theorem thresholdLevel_def (l₀ : ℕ) : thresholdLevel l₀ = Nat.log 5 l₀ + 6 :=
  rfl

private theorem pow_five_two_mul_sub_five_lt_levelCount {k : ℕ} (hk : 6 ≤ k) :
    5 ^ (2 * k - 5) < levelCount k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : 5 ^ (2 * (m + 6) - 5) < levelCount (m + 6) := ih (by omega)
    have hpos : 0 < m + 6 := by omega
    rw [show m + 1 + 6 = (m + 6) + 1 by omega, levelCount_succ_of_pos hpos]
    have hexp : 2 * ((m + 6) + 1) - 5 = (2 * (m + 6) - 5) + 2 := by omega
    rw [hexp, pow_add]
    have h57 : 5 ^ 7 ≤ 5 ^ (2 * (m + 6) - 5) := Nat.pow_le_pow_right (by omega) (by omega)
    have hbig : 27 ≤ levelCount (m + 6) := by
      have : 5 ^ 7 = 78125 := by decide
      omega
    obtain ⟨t, ht⟩ : ∃ t, levelCount (m + 6) = t + 1 := ⟨levelCount (m + 6) - 1, by omega⟩
    have ht26 : 26 ≤ t := by omega
    have hsq : 25 * levelCount (m + 6) < (levelCount (m + 6) - 1) ^ 2 := by
      rw [ht]
      simp only [Nat.add_sub_cancel]
      nlinarith
    have hmul : 5 ^ (2 * (m + 6) - 5) * 5 ^ 2 < 25 * levelCount (m + 6) := by
      rw [show 5 ^ 2 = 25 by decide, Nat.mul_comm 25 (levelCount (m + 6))]
      exact Nat.mul_lt_mul_of_pos_right hstep (by decide)
    exact lt_trans hmul hsq

/-- Explicit threshold bound: for every `k ≥ thresholdLevel l₀`, `l₀ * 5 ^ k < levelCount k`. -/
theorem thresholdLevel_spec (l₀ : ℕ) : ∀ k ≥ thresholdLevel l₀, l₀ * 5 ^ k < levelCount k := by
  intro k hk
  rcases Nat.eq_zero_or_pos l₀ with rfl | hl₀
  · simpa using lt_of_lt_of_le (by decide : 0 < 2) (two_le_levelCount k)
  · have hk6 : 6 ≤ k := by
      rw [thresholdLevel_def] at hk
      omega
    have hlog : l₀ < 5 ^ (Nat.log 5 l₀ + 1) := Nat.lt_pow_succ_log_self (by decide) l₀
    have hexp : Nat.log 5 l₀ + 1 + k ≤ 2 * k - 5 := by
      rw [thresholdLevel_def] at hk
      omega
    have hpow : l₀ * 5 ^ k < 5 ^ (Nat.log 5 l₀ + 1) * 5 ^ k :=
      Nat.mul_lt_mul_of_pos_right hlog (Nat.pow_pos (by decide))
    rw [← pow_add] at hpow
    exact lt_trans hpow (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hexp)
      (pow_five_two_mul_sub_five_lt_levelCount hk6))

/-- Existence of a threshold level `k₀` such that `l₀ * 5 ^ k < levelCount k`
for all `k ≥ k₀`. -/
theorem exists_levelCount_gt_mul_five_pow :
    ∀ l₀ : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, l₀ * 5 ^ k < levelCount k :=
  fun l₀ ↦ ⟨thresholdLevel l₀, thresholdLevel_spec l₀⟩

end Papers.arxiv_2306_15202
