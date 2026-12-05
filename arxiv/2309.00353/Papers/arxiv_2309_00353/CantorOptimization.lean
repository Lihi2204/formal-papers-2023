module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Bixuan Li, Nikita Shulga,
   "Metrical properties of the product of partial quotients with geometric mean in continued
   fractions", arXiv:2309.00353, https://arxiv.org/abs/2309.00353. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00353.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cantor Subset Optimization and Asymptotic Parameters for `E_B`

Formalization of the parameter optimization for the Cantor subset `F(A) ⊆ E_B` under standard Lean
axioms:

1. **Supremum and minimum calculus** (`hwx_iSup_prod`, `hwx_finset_inf'_insert`,
   `hwx_iSup_min_const`, `hwx_iSup_prod_min`): iterated section suprema, finite-set minimum
   insertion, and commutation of `⨆` with `min (·) b`.
2. **Recursive exponents `hRec`**: positivity, strict monotonicity, exact reciprocal finite sum,
   sharp lower bound `2 * s - 1 < l * hRec s l`, and asymptotic limit
   `n * hRec s n / s → 2 - s⁻¹` for `1 / 2 < s < 1`.
3. **Optimal sequences `optAlpha` and `optA`**: closed-form optimal parameters in `[1, B^(dn)]`,
   telescoping product `∏_{i=1}^n A_i(n) = B^(dn)`, and equalization of all `n` cover terms.
4. **Minimax attainment and corollaries**: optimality over `[1, B^(dn)]^(n-1)`, exact algebraic and
   logarithmic recurrences, monotonicity `A_1 ≤ ⋯ ≤ A_n`, and `log A_1(n) → (2 - s⁻¹) d log B`.
5. **Target set inclusion**: inclusion `optCantorApproxSet d t B s ⊆ constBaseSet d t B`.
-/

public section

namespace Papers.arxiv_2309_00353

open Filter GenContFract Set
open scoped Topology

/-! ### Supremum and Minimum Identities -/

/-- Iterated supremum over vertical sections `G_y = {x | (x, y) ∈ G}` for a nonempty bounded
function on `G ⊆ α × β`. -/
theorem hwx_iSup_prod {α : Type*} {β : Type*} {G : Set (α × β)} (hG : G.Nonempty)
    {g : α × β → ℝ} (hbdd : BddAbove (g '' G)) :
    (⨆ p : G, g p.1) =
      ⨆ y : Prod.snd '' G, ⨆ x : {x : α | (x, y.1) ∈ G}, g (x.1, y.1) := by
  obtain ⟨u, hu⟩ := hbdd
  have hneG : Nonempty G := hG.to_subtype
  have hneY : Nonempty (Prod.snd '' G) := (hG.image Prod.snd).to_subtype
  have hbddG : BddAbove (range fun p : G ↦ g p.1) :=
    ⟨u, fun _ ⟨p, hp⟩ ↦ hp ▸ hu (mem_image_of_mem g p.2)⟩
  have hneSec : ∀ y : Prod.snd '' G, Nonempty {x : α | (x, y.1) ∈ G} := fun y ↦ by
    rcases y.2 with ⟨⟨x, _⟩, hxy, rfl⟩; exact ⟨⟨x, hxy⟩⟩
  have hbddSec :
      ∀ y : Prod.snd '' G, BddAbove (range fun x : {x : α | (x, y.1) ∈ G} ↦ g (x.1, y.1)) :=
    fun y ↦ ⟨u, fun _ ⟨x, hx⟩ ↦ hx ▸ hu (mem_image_of_mem g x.2)⟩
  have hbddOuter :
      BddAbove (range fun y : Prod.snd '' G ↦ ⨆ x : {x : α | (x, y.1) ∈ G}, g (x.1, y.1)) :=
    ⟨u, fun _ ⟨y, hy⟩ ↦ hy ▸ by
      have : Nonempty {x : α | (x, y.1) ∈ G} := hneSec y
      exact ciSup_le fun x ↦ hu (mem_image_of_mem g x.2)⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_
    let y' : Prod.snd '' G := ⟨y, ⟨(x, y), hxy, rfl⟩⟩
    have : Nonempty {x : α | (x, y'.1) ∈ G} := hneSec y'
    exact (le_ciSup (hbddSec y') ⟨x, hxy⟩).trans (le_ciSup hbddOuter y')
  · refine ciSup_le fun y ↦ ?_
    have : Nonempty {x : α | (x, y.1) ∈ G} := hneSec y
    exact ciSup_le fun x ↦ le_ciSup hbddG ⟨(x.1, y.1), x.2⟩

/-- Inserting an element into a nonempty finset updates `Finset.inf'` via `min`. -/
theorem hwx_finset_inf'_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    (a : ι) (f : ι → ℝ) :
    (insert a s).inf' (Finset.insert_nonempty a s) f = min (s.inf' hs f) (f a) := by
  rw [Finset.inf'_insert, min_comm]

/-- Supremum commutes with `min (·) b` on nonempty bounded images. -/
theorem hwx_iSup_min_const {α : Type*} {G : Set α} (hG : G.Nonempty) (a : α → ℝ)
    (hbdd : BddAbove (a '' G)) (b : ℝ) :
    (⨆ x : G, min (a x.1) b) = min (⨆ x : G, a x.1) b := by
  have : Nonempty G := hG.to_subtype
  obtain ⟨u, hu⟩ := hbdd
  have hbddA : BddAbove (range fun x : G ↦ a x.1) :=
    ⟨u, fun _ ⟨x, hx⟩ ↦ hx ▸ hu (mem_image_of_mem a x.2)⟩
  have hbddMin : BddAbove (range fun x : G ↦ min (a x.1) b) :=
    ⟨b, fun _ ⟨x, hx⟩ ↦ hx ▸ min_le_right _ _⟩
  refine le_antisymm (ciSup_le fun x ↦ min_le_min (le_ciSup hbddA x) le_rfl) ?_
  by_cases hle : (⨆ x : G, a x.1) ≤ b
  · rw [min_eq_left hle]
    exact ciSup_le fun x ↦ by
      simpa [min_eq_left ((le_ciSup hbddA x).trans hle)] using le_ciSup hbddMin x
  · push Not at hle
    rw [min_eq_right hle.le]
    have hex : ∃ x : G, b ≤ a x.1 := by
      by_contra hno; push Not at hno
      exact hle.not_ge (ciSup_le fun x ↦ (hno x).le)
    obtain ⟨x, hx⟩ := hex
    simpa [min_eq_right hx] using le_ciSup hbddMin x

/-- Combined section-supremum and `min` reduction for `(⨆ p : G, min (g p.1) (h p.1.2))`. -/
theorem hwx_iSup_prod_min {α : Type*} {β : Type*} {G : Set (α × β)} (hG : G.Nonempty)
    {g : α × β → ℝ} (hbdd : BddAbove (g '' G)) (h : β → ℝ) :
    (⨆ p : G, min (g p.1) (h p.1.2)) =
      ⨆ y : Prod.snd '' G, min (⨆ x : {x : α | (x, y.1) ∈ G}, g (x.1, y.1)) (h y.1) := by
  obtain ⟨u, hu⟩ := hbdd
  have hbddMin : BddAbove ((fun p : α × β ↦ min (g p) (h p.2)) '' G) :=
    ⟨u, fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ (min_le_left _ _).trans (hu (mem_image_of_mem g hp))⟩
  rw [hwx_iSup_prod hG hbddMin]
  refine iSup_congr fun y ↦ ?_
  have hne : {x : α | (x, y.1) ∈ G}.Nonempty := by
    rcases y.2 with ⟨⟨x, y'⟩, hxy, rfl⟩
    exact ⟨x, hxy⟩
  have hbddSec : BddAbove ((fun x : α ↦ g (x, y.1)) '' {x : α | (x, y.1) ∈ G}) :=
    ⟨u, fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ hu (mem_image_of_mem g hx)⟩
  exact hwx_iSup_min_const hne (fun x ↦ g (x, y.1)) hbddSec (h y.1)

/-! ### Recursive Sequence `hRec` -/

/-- Recursive exponent sequence `h_l(s)` satisfying `h_1(s) = s` and
`h_{l+1}(s) = s h_l(s) / (1 - s + (l + 1) h_l(s))` for `l ≥ 1`. -/
noncomputable def hRec (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => s
  | l + 2 => s * hRec s (l + 1) / (1 - s + ((l : ℝ) + 2) * hRec s (l + 1))

theorem hRec_def (s : ℝ) :
    hRec s = fun
      | 0 => 0
      | 1 => s
      | l + 2 => s * hRec s (l + 1) / (1 - s + ((l : ℝ) + 2) * hRec s (l + 1)) := by
  ext l
  rcases l with _ | _ | l <;> rfl

@[simp, grind =]
theorem hRec_zero (s : ℝ) : hRec s 0 = 0 := by rfl

@[simp, grind =]
theorem hRec_one (s : ℝ) : hRec s 1 = s := by rfl

theorem hRec_add_two (s : ℝ) (l : ℕ) :
    hRec s (l + 2) = s * hRec s (l + 1) / (1 - s + ((l : ℝ) + 2) * hRec s (l + 1)) := by rfl

theorem hRec_succ_of_one_le (s : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    hRec s (l + 1) = s * hRec s l / (1 - s + ((l : ℝ) + 1) * hRec s l) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [show m + 1 + 1 = m + 2 by ring, hRec_add_two]
  push_cast
  ring_nf

/-- Positivity `0 < hRec s l` for `0 < s < 1` and `1 ≤ l`. -/
theorem hRec_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {l : ℕ} (hl : 1 ≤ l) :
    0 < hRec s l := by
  induction l, hl using Nat.le_induction with
  | base => simpa using hs0
  | succ k hk ih =>
    rw [hRec_succ_of_one_le s hk]
    have hden : 0 < 1 - s + ((k : ℝ) + 1) * hRec s k := by
      have : 0 ≤ ((k : ℝ) + 1) * hRec s k := by positivity
      linarith
    exact div_pos (mul_pos hs0 ih) hden

/-- Positivity of the denominator `1 - s + (l + 1) * hRec s l` for `0 < s < 1` and `1 ≤ l`. -/
theorem hRec_denom_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {l : ℕ} (hl : 1 ≤ l) :
    0 < 1 - s + ((l : ℝ) + 1) * hRec s l := by
  have hpos := hRec_pos hs0 hs1 hl
  have : 0 ≤ ((l : ℝ) + 1) * hRec s l := by positivity
  linarith

/-- Reciprocal recurrence `s / hRec s (l + 1) = (1 - s) / hRec s l + (l + 1)`. -/
theorem s_div_hRec_succ {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {l : ℕ} (hl : 1 ≤ l) :
    s / hRec s (l + 1) = (1 - s) / hRec s l + ((l : ℝ) + 1) := by
  have hpos := hRec_pos hs0 hs1 hl
  have hden := hRec_denom_pos hs0 hs1 hl
  rw [hRec_succ_of_one_le s hl]
  field_simp [hs0.ne', hpos.ne', hden.ne']

/-- Explicit finite-sum formula for `1 / hRec s l`. -/
theorem one_div_hRec_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {l : ℕ} (hl : 1 ≤ l) :
    1 / hRec s l = (1 / s) * ∑ j ∈ Finset.Icc 1 l, (j : ℝ) * ((1 - s) / s) ^ (l - j) := by
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hrec : 1 / hRec s (k + 1) =
        ((1 - s) / s) * (1 / hRec s k) + ((k : ℝ) + 1) / s := by
      have hsdiv := s_div_hRec_succ hs0 hs1 hk
      have h1 : 1 / hRec s (k + 1) = (s / hRec s (k + 1)) / s := by field_simp [hs0.ne']
      rw [h1, hsdiv]; ring
    have hsum :
        ((1 - s) / s) * ((1 / s) * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * ((1 - s) / s) ^ (k - j)) =
          (1 / s) * ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * ((1 - s) / s) ^ (k + 1 - j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      rw [show k + 1 - j = k - j + 1 by omega, pow_succ']
      ring
    rw [hrec, ih, hsum, Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, mul_one]
    push_cast; ring

/-- Sharp lower bound `2 * s - 1 < l * hRec s l` for all `0 < s < 1` and `1 ≤ l`. -/
theorem two_mul_sub_one_lt_mul_hRec {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {l : ℕ} (hl : 1 ≤ l) :
    2 * s - 1 < (l : ℝ) * hRec s l := by
  have hpos := hRec_pos hs0 hs1 hl
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  by_cases hs_half : s ≤ 1 / 2
  · exact lt_of_le_of_lt (by linarith) (mul_pos hl_pos hpos)
  · push Not at hs_half
    set r : ℝ := (1 - s) / s
    have hr0 : 0 < r := div_pos (sub_pos.mpr hs1) hs0
    have hr1 : r < 1 := (div_lt_one hs0).mpr (by linarith)
    have hsum_le :
        ∑ j ∈ Finset.Icc 1 l, (j : ℝ) * r ^ (l - j) ≤ (l : ℝ) * ∑ k ∈ Finset.range l, r ^ k := by
      have hle :
          ∑ j ∈ Finset.Icc 1 l, (j : ℝ) * r ^ (l - j) ≤
            ∑ j ∈ Finset.Icc 1 l, (l : ℝ) * r ^ (l - j) :=
        Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2)
            (pow_nonneg hr0.le _)
      refine hle.trans_eq ?_
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun j _ ↦ l - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
        (fun k hk ↦ ⟨l - k, Finset.mem_Icc.mpr (by
          have := Finset.mem_range.mp hk; omega), by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ ↦ rfl)
    have hgeom : ∑ k ∈ Finset.range l, r ^ k < s / (2 * s - 1) := by
      rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      have h1r : 1 - r = (2 * s - 1) / s := by dsimp [r]; field_simp [hs0.ne']; ring
      have hdiv : (1 - r ^ l) / (1 - r) < 1 / (1 - r) :=
        div_lt_div_of_pos_right (by linarith [pow_pos hr0 l]) (sub_pos.mpr hr1)
      have heq_s : 1 / (1 - r) = s / (2 * s - 1) := by rw [h1r, one_div_div]
      linarith
    have hinv_lt : 1 / hRec s l < (l : ℝ) / (2 * s - 1) := by
      rw [one_div_hRec_eq hs0 hs1 hl]
      calc
        (1 / s) * ∑ j ∈ Finset.Icc 1 l, (j : ℝ) * r ^ (l - j)
            ≤ (1 / s) * ((l : ℝ) * ∑ k ∈ Finset.range l, r ^ k) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ < (1 / s) * ((l : ℝ) * (s / (2 * s - 1))) := by gcongr
        _ = (l : ℝ) / (2 * s - 1) := by field_simp [hs0.ne', (by linarith : 2 * s - 1 ≠ 0)]
    have hmul : (2 * s - 1) / hRec s l < (l : ℝ) := by
      rw [div_eq_mul_one_div, mul_comm]
      exact (lt_div_iff₀ (by linarith : 0 < 2 * s - 1)).mp hinv_lt
    exact (div_lt_iff₀ hpos).mp hmul

/-- Sharp lower bound `2 * s - 1 < (l + 1) * hRec s l` for `0 < s < 1` and `1 ≤ l`. -/
theorem two_mul_sub_one_lt_succ_mul_hRec {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {l : ℕ}
    (hl : 1 ≤ l) :
    2 * s - 1 < ((l : ℝ) + 1) * hRec s l := by
  have hpos := hRec_pos hs0 hs1 hl
  exact (two_mul_sub_one_lt_mul_hRec hs0 hs1 hl).trans (by nlinarith)

/-- Strict upper bound `s / (1 - s + (l + 1) * hRec s l) < 1` for `0 < s < 1` and `1 ≤ l`. -/
theorem s_div_hRec_denom_lt_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {l : ℕ} (hl : 1 ≤ l) :
    s / (1 - s + ((l : ℝ) + 1) * hRec s l) < 1 := by
  rw [div_lt_one (hRec_denom_pos hs0 hs1 hl)]
  linarith [two_mul_sub_one_lt_succ_mul_hRec hs0 hs1 hl]

/-- Positivity `0 < s / (1 - s + (l + 1) * hRec s l)` for `0 < s < 1` and `1 ≤ l`. -/
theorem s_div_hRec_denom_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {l : ℕ} (hl : 1 ≤ l) :
    0 < s / (1 - s + ((l : ℝ) + 1) * hRec s l) :=
  div_pos hs0 (hRec_denom_pos hs0 hs1 hl)

/-- Strict step-wise decrease `hRec s (l + 1) < hRec s l` for `0 < s < 1` and `1 ≤ l`. -/
theorem hRec_succ_lt {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {l : ℕ} (hl : 1 ≤ l) :
    hRec s (l + 1) < hRec s l := by
  have hpos := hRec_pos hs0 hs1 hl
  rw [hRec_succ_of_one_le s hl, mul_div_right_comm]
  exact mul_lt_of_lt_one_left hpos (s_div_hRec_denom_lt_one hs0 hs1 hl)

/-- Antitonicity `hRec s l ≤ hRec s k` for `1 ≤ k ≤ l` and `0 < s < 1`. -/
theorem hRec_anti {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    hRec s l ≤ hRec s k := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (hRec_succ_lt hs0 hs1 (hk.trans hm)).le.trans ih

/-- Upper bound `hRec s l ≤ s` for `0 < s < 1` and `1 ≤ l`. -/
theorem hRec_le_s {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {l : ℕ} (hl : 1 ≤ l) :
    hRec s l ≤ s :=
  (hRec_anti hs0 hs1 le_rfl hl).trans_eq (hRec_one s)

/-- Asymptotic limit `n * hRec s n / s → 2 - s⁻¹` for `1 / 2 < s < 1`. -/
theorem tendsto_mul_hRec_div {s : ℝ} (hs0 : 1 / 2 < s) (hs1 : s < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * hRec s n / s) atTop (𝓝 (2 - s⁻¹)) := by
  have hs_pos : 0 < s := by linarith
  set r : ℝ := (1 - s) / s
  have hr0 : 0 < r := div_pos (sub_pos.mpr hs1) hs_pos
  have hr1 : r < 1 := (div_lt_one hs_pos).mpr (by linarith)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1r_eq : 1 - r = 2 - s⁻¹ := by dsimp [r]; field_simp [hs_pos.ne']; ring
  have hS1_bound : ∀ n : ℕ, ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
    intro n
    set S₁ : ℝ := ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k
    have hshift : S₁ + (n : ℝ) * r ^ n = ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * r ^ (k + 1) := by
      rw [← Finset.sum_range_succ (fun k ↦ (k : ℝ) * r ^ k) n, Finset.sum_range_succ',
        Nat.cast_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
    have hdiff : (1 - r) * S₁ + (n : ℝ) * r ^ n = ∑ k ∈ Finset.range n, r ^ (k + 1) := by
      have hrsum : r * S₁ = ∑ k ∈ Finset.range n, (k : ℝ) * r ^ (k + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
      calc
        (1 - r) * S₁ + (n : ℝ) * r ^ n = (S₁ + (n : ℝ) * r ^ n) - r * S₁ := by ring
        _ = ∑ k ∈ Finset.range n, (((k : ℝ) + 1) * r ^ (k + 1) - (k : ℝ) * r ^ (k + 1)) := by
          rw [hshift, hrsum, Finset.sum_sub_distrib]
        _ = ∑ k ∈ Finset.range n, r ^ (k + 1) := Finset.sum_congr rfl fun k _ ↦ by ring
    have hrpow : ∑ k ∈ Finset.range n, r ^ (k + 1) ≤ 1 / (1 - r) := by
      have h1 : ∑ k ∈ Finset.range n, r ^ (k + 1) = r * ∑ k ∈ Finset.range n, r ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ', mul_comm]
      rw [h1, geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      have hnonneg : 0 ≤ (1 - r ^ n) / (1 - r) :=
        div_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)) h1r_pos.le
      have hle1 : (1 - r ^ n) / (1 - r) ≤ 1 / (1 - r) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le n]) h1r_pos.le
      exact (mul_le_mul hr1.le hle1 hnonneg zero_le_one).trans_eq (one_mul _)
    have hnr : 0 ≤ (n : ℝ) * r ^ n := by positivity
    exact ((le_div_iff₀' h1r_pos).mpr (by linarith)).trans_eq (by rw [div_div, sq])
  have hgeom_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, r ^ k) atTop (𝓝 (1 - r)⁻¹) := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 - r ^ n) / (1 - r)) atTop (𝓝 ((1 - 0) / (1 - r))) :=
      (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)).div_const (1 - r)
    rw [sub_zero, one_div] at hlim
    exact hlim.congr fun n ↦ by rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  have htail_lim :
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (k : ℝ) * r ^ k) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (fun n ↦ div_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity) (Nat.cast_nonneg n))
      (fun n ↦ div_le_div_of_nonneg_right (hS1_bound n) (Nat.cast_nonneg n))
  have hrec_lim : Tendsto (fun n : ℕ ↦ s / ((n : ℝ) * hRec s n)) atTop (𝓝 (1 - r)⁻¹) := by
    have hsub := hgeom_lim.sub htail_lim
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrev :
        ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * r ^ (n - j) =
          ∑ k ∈ Finset.range n, ((n : ℝ) - (k : ℝ)) * r ^ k :=
      Finset.sum_bij (fun j _ ↦ n - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
        (fun k hk ↦ ⟨n - k, Finset.mem_Icc.mpr (by
          have := Finset.mem_range.mp hk; omega), by have := Finset.mem_range.mp hk; omega⟩)
        (fun j hj ↦ by rw [Nat.cast_sub (Finset.mem_Icc.mp hj).2]; ring)
    have heq : s / ((n : ℝ) * hRec s n) = (1 / (n : ℝ)) * (s * (1 / hRec s n)) := by ring
    rw [heq, one_div_hRec_eq hs_pos hs1 hn, show s * ((1 / s) * _) = _ by
      rw [← mul_assoc, mul_one_div_cancel hs_pos.ne', one_mul], hrev]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hn_pos.ne']
  have hinv := hrec_lim.inv₀ (inv_ne_zero h1r_pos.ne')
  rw [inv_inv, h1r_eq] at hinv
  exact hinv.congr fun n ↦ inv_div _ _

/-! ### Optimal Sequences `optAlpha` and `optA` -/

/-- Optimal cumulative threshold `α_k(n) = (B^(dn))^(hRec s n / hRec s k)` with `α_0(n) = 1`. -/
noncomputable def optAlpha (B : ℝ) (d n : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else (B ^ (d * n)) ^ (hRec s n / hRec s k)

theorem optAlpha_def (B : ℝ) (d n : ℕ) (s : ℝ) (k : ℕ) :
    optAlpha B d n s k = if k = 0 then 1 else (B ^ (d * n)) ^ (hRec s n / hRec s k) := by rfl

theorem optAlpha_apply (B : ℝ) (d n : ℕ) (s : ℝ) (k : ℕ) :
    optAlpha B d n s k = if k = 0 then 1 else (B ^ (d * n)) ^ (hRec s n / hRec s k) := by rfl

@[simp, grind =]
theorem optAlpha_zero (B : ℝ) (d n : ℕ) (s : ℝ) : optAlpha B d n s 0 = 1 := by
  rw [optAlpha_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

theorem optAlpha_succ (B : ℝ) (d n : ℕ) (s : ℝ) (k : ℕ) :
    optAlpha B d n s (k + 1) = (B ^ (d * n)) ^ (hRec s n / hRec s (k + 1)) := by
  rw [optAlpha_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))]

theorem optAlpha_of_one_le (B : ℝ) (d n : ℕ) (s : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    optAlpha B d n s k = (B ^ (d * n)) ^ (hRec s n / hRec s k) := by
  rw [optAlpha_apply, ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Value at `k = n`: `optAlpha B d n s n = B ^ (d * n)`. -/
theorem optAlpha_self_eq (B : ℝ) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    optAlpha B d n s n = B ^ (d * n) := by
  rw [optAlpha_of_one_le B d n s hn, div_self (hRec_pos hs0 hs1 hn).ne', Real.rpow_one]

/-- Lower bound `1 ≤ optAlpha B d n s k` for `1 ≤ B`, `0 < s < 1`, `1 ≤ n`. -/
theorem one_le_optAlpha {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) :
    1 ≤ optAlpha B d n s k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [optAlpha_of_one_le B d n s hk]
    exact Real.one_le_rpow (one_le_pow₀ hB)
      (div_nonneg (hRec_pos hs0 hs1 hn).le (hRec_pos hs0 hs1 hk).le)

/-- Upper bound `optAlpha B d n s k ≤ B ^ (d * n)` for `k ≤ n`. -/
theorem optAlpha_le_pow {B : ℝ} (hB : 1 ≤ B) (d n : ℕ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ} (hkn : k ≤ n) :
    optAlpha B d n s k ≤ B ^ (d * n) := by
  have hpow : 1 ≤ B ^ (d * n) := one_le_pow₀ hB
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hpow
  · rw [optAlpha_of_one_le B d n s hk]
    have hexp : hRec s n / hRec s k ≤ 1 :=
      (div_le_one (hRec_pos hs0 hs1 hk)).mpr (hRec_anti hs0 hs1 hk hkn)
    exact (Real.rpow_le_rpow_of_exponent_le hpow hexp).trans_eq (Real.rpow_one _)

/-- Monotonicity `optAlpha B d n s k₁ ≤ optAlpha B d n s k₂` for `k₁ ≤ k₂`. -/
theorem optAlpha_mono {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    optAlpha B d n s k₁ ≤ optAlpha B d n s k₂ := by
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk1
  · rw [optAlpha_zero]
    exact one_le_optAlpha hB d hn hs0 hs1 k₂
  · have hk2 : 1 ≤ k₂ := hk1.trans_le hk
    rw [optAlpha_of_one_le B d n s hk1, optAlpha_of_one_le B d n s hk2]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hB)
      (div_le_div_of_nonneg_left (hRec_pos hs0 hs1 hn).le (hRec_pos hs0 hs1 hk2)
        (hRec_anti hs0 hs1 hk1 hk))

/-- Optimal step ratio `A_k(n) = α_k(n) / α_{k-1}(n)`. -/
noncomputable def optA (B : ℝ) (d n : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  optAlpha B d n s k / optAlpha B d n s (k - 1)

theorem optA_def (B : ℝ) (d n : ℕ) (s : ℝ) (k : ℕ) :
    optA B d n s k = optAlpha B d n s k / optAlpha B d n s (k - 1) := by rfl

theorem optA_apply (B : ℝ) (d n : ℕ) (s : ℝ) (k : ℕ) :
    optA B d n s k = optAlpha B d n s k / optAlpha B d n s (k - 1) := by rfl

@[simp, grind =]
theorem optA_zero (B : ℝ) (d n : ℕ) (s : ℝ) : optA B d n s 0 = 1 := by
  rw [optA_apply, Nat.zero_sub, optAlpha_zero, div_one]

/-- Lower bound `1 ≤ optA B d n s k` for `1 ≤ B`, `0 < s < 1`, `1 ≤ n`. -/
theorem one_le_optA {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) :
    1 ≤ optA B d n s k := by
  rw [optA_apply]
  have hden : 0 < optAlpha B d n s (k - 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_optAlpha hB d hn hs0 hs1 (k - 1))
  exact (one_le_div hden).mpr (optAlpha_mono hB d hn hs0 hs1 (Nat.sub_le k 1))

/-- Upper bound `optA B d n s k ≤ B ^ (d * n)` for `k ≤ n`. -/
theorem optA_le_pow {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ} (hkn : k ≤ n) :
    optA B d n s k ≤ B ^ (d * n) := by
  rw [optA_apply]
  have h1 : 1 ≤ optAlpha B d n s (k - 1) := one_le_optAlpha hB d hn hs0 hs1 (k - 1)
  exact (div_le_self (lt_of_lt_of_le zero_lt_one
    (one_le_optAlpha hB d hn hs0 hs1 k)).le h1).trans (optAlpha_le_pow hB d n hs0 hs1 hkn)

/-- Telescoping product `∏_{i=1}^k A_i(n) = α_k(n)`. -/
theorem prod_optA_eq_optAlpha {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, optA B d n s i = optAlpha B d n s k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, optA_apply, Nat.add_sub_cancel]
    exact mul_div_cancel₀ _ (lt_of_lt_of_le zero_lt_one (one_le_optAlpha hB d hn hs0 hs1 m)).ne'

/-- Full product `∏_{i=1}^n A_i(n) = B ^ (d * n)`. -/
theorem prod_optA_eq_pow {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∏ i ∈ Finset.Icc 1 n, optA B d n s i = B ^ (d * n) := by
  rw [prod_optA_eq_optAlpha hB d hn hs0 hs1 n, optAlpha_self_eq B d hn hs0 hs1]

/-! ### Potential Minimax Proposition `\ref{pro1}` and `\eqref{cor1}`–`\eqref{cor4}` -/

/-- Extended parameter sequence appending `α_0 = 1` and `α_n = B ^ (d * n)` around
`α : Fin (n - 1) → ℝ`. -/
noncomputable def extAlpha (B : ℝ) (d n : ℕ) (α : Fin (n - 1) → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 else if h : i - 1 < n - 1 then α ⟨i - 1, h⟩ else B ^ (d * n)

theorem extAlpha_def (B : ℝ) (d n : ℕ) (α : Fin (n - 1) → ℝ) (i : ℕ) :
    extAlpha B d n α i =
      if i = 0 then 1 else if h : i - 1 < n - 1 then α ⟨i - 1, h⟩ else B ^ (d * n) := by rfl

@[simp, grind =]
theorem extAlpha_zero (B : ℝ) (d n : ℕ) (α : Fin (n - 1) → ℝ) :
    extAlpha B d n α 0 = 1 := by
  rw [extAlpha_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Cover potential term `((α_{i-1}^(1-s)) * α_i^(-s))^(1/i)` for `1 ≤ i ≤ n`. -/
noncomputable def potTerm (B : ℝ) (d n : ℕ) (s : ℝ) (α : Fin (n - 1) → ℝ) (i : ℕ) : ℝ :=
  ((extAlpha B d n α (i - 1)) ^ (1 - s) * (extAlpha B d n α i) ^ (-s)) ^ ((i : ℝ)⁻¹)

theorem potTerm_def (B : ℝ) (d n : ℕ) (s : ℝ) (α : Fin (n - 1) → ℝ) (i : ℕ) :
    potTerm B d n s α i =
      ((extAlpha B d n α (i - 1)) ^ (1 - s) * (extAlpha B d n α i) ^ (-s)) ^ ((i : ℝ)⁻¹) := by rfl

theorem potTerm_apply (B : ℝ) (d n : ℕ) (s : ℝ) (α : Fin (n - 1) → ℝ) (i : ℕ) :
    potTerm B d n s α i =
      ((extAlpha B d n α (i - 1)) ^ (1 - s) * (extAlpha B d n α i) ^ (-s)) ^ ((i : ℝ)⁻¹) := by rfl

/-- Minimum of the `n` cover potential terms over `1 ≤ i ≤ n`. -/
noncomputable def minPotTerm (B : ℝ) (d n : ℕ) (s : ℝ) (α : Fin (n - 1) → ℝ) : ℝ :=
  if hn : 1 ≤ n then (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (potTerm B d n s α)
  else 0

theorem minPotTerm_def (B : ℝ) (d n : ℕ) (s : ℝ) (α : Fin (n - 1) → ℝ) :
    minPotTerm B d n s α =
      if hn : 1 ≤ n then (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (potTerm B d n s α)
      else 0 := by rfl

theorem minPotTerm_eq_inf' (B : ℝ) (d : ℕ) {n : ℕ} (hn : 1 ≤ n) (s : ℝ)
    (α : Fin (n - 1) → ℝ) :
    minPotTerm B d n s α =
      (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) (potTerm B d n s α) := by
  rw [minPotTerm_def]
  split_ifs
  rfl

private lemma extAlpha_optAlpha_eq (B : ℝ) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {i : ℕ} (hi : i ≤ n) :
    extAlpha B d n (fun k ↦ optAlpha B d n s (k.1 + 1)) i = optAlpha B d n s i := by
  rw [extAlpha_def]
  split_ifs with h0 hlt
  · subst h0; simp
  · dsimp only
    rw [show i - 1 + 1 = i by omega]
  · have hin : i = n := by omega
    subst hin
    exact (optAlpha_self_eq B d hn hs0 hs1).symm

/-- Equalization of all `n` cover potential terms at `optAlpha`. -/
theorem potTerm_optAlpha_eq {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    potTerm B d n s (fun k ↦ optAlpha B d n s (k.1 + 1)) i = (B ^ (d * n)) ^ (-hRec s n) := by
  have hpow_pos : 0 < B ^ (d * n) := pow_pos (lt_of_lt_of_le zero_lt_one hB) _
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
  rw [potTerm_apply, extAlpha_optAlpha_eq B d hn hs0 hs1 (by omega),
    extAlpha_optAlpha_eq B d hn hs0 hs1 hin]
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · simp only [Nat.sub_self, optAlpha_zero, Real.one_rpow, one_mul, Nat.cast_one, inv_one,
      Real.rpow_one]
    rw [optAlpha_of_one_le B d n s le_rfl, hRec_one, ← Real.rpow_mul hpow_pos.le]
    congr 1; field_simp [hs0.ne']
  · have him1 : 1 ≤ i - 1 := by omega
    have h1 : i = (i - 1) + 1 := by omega
    rw [optAlpha_of_one_le B d n s him1, optAlpha_of_one_le B d n s hi1,
      ← Real.rpow_mul hpow_pos.le, ← Real.rpow_mul hpow_pos.le, ← Real.rpow_add hpow_pos,
      ← Real.rpow_mul hpow_pos.le]
    congr 1
    have hsdiv := s_div_hRec_succ hs0 hs1 him1
    have hcast : (((i - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by
      rw [← Nat.cast_succ, show (i - 1).succ = i by omega]
    rw [← h1, hcast] at hsdiv
    have hsub : (1 - s) / hRec s (i - 1) - s / hRec s i = -(i : ℝ) := by linarith
    calc
      (hRec s n / hRec s (i - 1) * (1 - s) + hRec s n / hRec s i * -s) * (i : ℝ)⁻¹
          = hRec s n * ((1 - s) / hRec s (i - 1) - s / hRec s i) * (i : ℝ)⁻¹ := by ring
      _ = hRec s n * -(i : ℝ) * (i : ℝ)⁻¹ := by rw [hsub]
      _ = -hRec s n := by field_simp [hi_pos.ne']

/-- Exact value of `minPotTerm` at `optAlpha`. -/
theorem minPotTerm_optAlpha_eq {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    minPotTerm B d n s (fun k ↦ optAlpha B d n s (k.1 + 1)) = (B ^ (d * n)) ^ (-hRec s n) := by
  rw [minPotTerm_eq_inf' B d hn]
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)).trans_eq
      (potTerm_optAlpha_eq hB d hn hs0 hs1 le_rfl hn)
  · refine Finset.le_inf' _ _ fun i hi ↦ ?_
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    exact (potTerm_optAlpha_eq hB d hn hs0 hs1 hi1 hin).symm.le

private lemma min_rpow_le_hRec_succ {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {m : ℕ} (hm : 1 ≤ m)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min (x ^ (-hRec s m)) ((x ^ (1 - s) * y ^ (-s)) ^ (((m : ℝ) + 1)⁻¹)) ≤
      y ^ (-hRec s (m + 1)) := by
  set D : ℝ := 1 - s + ((m : ℝ) + 1) * hRec s m
  have hD : 0 < D := hRec_denom_pos hs0 hs1 hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set x0 : ℝ := y ^ (s / D)
  have hx0_pos : 0 < x0 := Real.rpow_pos_of_pos hy _
  have hL : x0 ^ (-hRec s m) = y ^ (-hRec s (m + 1)) := by
    rw [← Real.rpow_mul hy.le, hRec_succ_of_one_le s hm]
    congr 1; dsimp [D]; ring
  have hR : (x0 ^ (1 - s) * y ^ (-s)) ^ (((m : ℝ) + 1)⁻¹) = y ^ (-hRec s (m + 1)) := by
    rw [← Real.rpow_mul hy.le, ← Real.rpow_add hy, ← Real.rpow_mul hy.le,
      hRec_succ_of_one_le s hm]
    congr 1
    dsimp [D] at hD ⊢
    field_simp [hD.ne', hm1_pos.ne']
    ring
  rcases le_or_gt x x0 with hle | hgt
  · refine (min_le_right _ _).trans ?_
    rw [← hR]
    refine Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _)) ?_
      (inv_nonneg.mpr hm1_pos.le)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hle (by linarith))
      (Real.rpow_nonneg hy.le _)
  · refine (min_le_left _ _).trans ?_
    rw [← hL]
    exact Real.rpow_le_rpow_of_nonpos hx0_pos hgt.le (neg_nonpos.mpr (hRec_pos hs0 hs1 hm).le)

private lemma prefix_inf_le_hRec {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {m : ℕ} (hm : 1 ≤ m)
    {β : ℕ → ℝ} (hβ0 : β 0 = 1) (hβ_pos : ∀ i, 1 ≤ i → i ≤ m → 0 < β i) :
    (Finset.Icc 1 m).inf' (Finset.nonempty_Icc.mpr hm)
        (fun i ↦ ((β (i - 1)) ^ (1 - s) * (β i) ^ (-s)) ^ ((i : ℝ)⁻¹)) ≤
      (β m) ^ (-hRec s m) := by
  induction m, hm using Nat.le_induction with
  | base => simp [Finset.Icc_self, hβ0]
  | succ k hk ih =>
    have hk_pos : ∀ i, 1 ≤ i → i ≤ k → 0 < β i := fun i hi1 hik ↦ hβ_pos i hi1 (by omega)
    have hinsert : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hinf :
        (Finset.Icc 1 (k + 1)).inf' (Finset.nonempty_Icc.mpr (by omega))
            (fun i ↦ ((β (i - 1)) ^ (1 - s) * (β i) ^ (-s)) ^ ((i : ℝ)⁻¹)) =
          min ((Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
              (fun i ↦ ((β (i - 1)) ^ (1 - s) * (β i) ^ (-s)) ^ ((i : ℝ)⁻¹)))
            (((β k) ^ (1 - s) * (β (k + 1)) ^ (-s)) ^ (((k : ℝ) + 1)⁻¹)) := by
      have hmin := hwx_finset_inf'_insert (Finset.nonempty_Icc.mpr hk) (k + 1)
        (fun i ↦ ((β (i - 1)) ^ (1 - s) * (β i) ^ (-s)) ^ ((i : ℝ)⁻¹))
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hmin
      simpa only [← hinsert] using hmin
    rw [hinf]
    exact (min_le_min (ih hk_pos) le_rfl).trans
      (min_rpow_le_hRec_succ hs0 hs1 hk (hβ_pos k hk (by omega)) (hβ_pos (k + 1) (by omega) le_rfl))

/-- Proposition `\ref{pro1}` (upper bound): for every `α : Fin (n - 1) → ℝ` with `∀ k, 1 ≤ α k`,
`minPotTerm B d n s α ≤ (B ^ (d * n)) ^ (-hRec s n)`. -/
theorem minPotTerm_le_opt {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {α : Fin (n - 1) → ℝ} (hα : ∀ k, 1 ≤ α k) :
    minPotTerm B d n s α ≤ (B ^ (d * n)) ^ (-hRec s n) := by
  rw [minPotTerm_eq_inf' B d hn]
  have hβ0 : extAlpha B d n α 0 = 1 := extAlpha_zero B d n α
  have hβ_pos : ∀ i, 1 ≤ i → i ≤ n → 0 < extAlpha B d n α i := fun i hi1 hin ↦ by
    rw [extAlpha_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    split_ifs
    · exact lt_of_lt_of_le zero_lt_one (hα _)
    · exact pow_pos (lt_of_lt_of_le zero_lt_one hB) _
  have hle := prefix_inf_le_hRec hs0 hs1 hn hβ0 hβ_pos
  have hlast : extAlpha B d n α n = B ^ (d * n) := by
    rw [extAlpha_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
      dite_eq_right_iff.mpr (fun h ↦ by omega)]
  simpa only [potTerm_def, hlast] using hle

/-- Proposition `\ref{pro1}` (supremum attainment): on `[1, B ^ (d * n)] ^ (n - 1)`, the supremum
of `minPotTerm B d n s α` equals `(B ^ (d * n)) ^ (-hRec s n)` and is attained at `optAlpha`. -/
theorem iSup_minPotTerm_eq {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (⨆ α : {α : Fin (n - 1) → ℝ | ∀ k, α k ∈ Icc 1 (B ^ (d * n))}, minPotTerm B d n s α.1) =
      (B ^ (d * n)) ^ (-hRec s n) := by
  let optVec : Fin (n - 1) → ℝ := fun k ↦ optAlpha B d n s (k.1 + 1)
  have hopt_mem : ∀ k : Fin (n - 1), optVec k ∈ Icc 1 (B ^ (d * n)) := fun k ↦
    ⟨one_le_optAlpha hB d hn hs0 hs1 (k.1 + 1), optAlpha_le_pow hB d n hs0 hs1 (by omega)⟩
  have : Nonempty {α : Fin (n - 1) → ℝ | ∀ k, α k ∈ Icc 1 (B ^ (d * n))} := ⟨⟨optVec, hopt_mem⟩⟩
  have hbdd :
      BddAbove
        (range fun α : {α : Fin (n - 1) → ℝ | ∀ k, α k ∈ Icc 1 (B ^ (d * n))} ↦
          minPotTerm B d n s α.1) :=
    ⟨(B ^ (d * n)) ^ (-hRec s n), fun _ ⟨α, hα⟩ ↦
      hα ▸ minPotTerm_le_opt hB d hn hs0 hs1 fun k ↦ (α.2 k).1⟩
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun α ↦ minPotTerm_le_opt hB d hn hs0 hs1 fun k ↦ (α.2 k).1
  · exact (minPotTerm_optAlpha_eq hB d hn hs0 hs1).symm.le.trans
      (le_ciSup hbdd ⟨optVec, hopt_mem⟩)

/-- Corollary `\eqref{cor1}`: `∏_{i=1}^k A_i = A_1^(-s k) * A_k^(1 - s) * (∏_{i=1}^k A_i)^(2s)`
for `1 ≤ k ≤ n`. -/
theorem prod_optA_eq_cor1 {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∏ i ∈ Finset.Icc 1 k, optA B d n s i =
      (optA B d n s 1) ^ (-s * (k : ℝ)) * (optA B d n s k) ^ (1 - s) *
        (∏ i ∈ Finset.Icc 1 k, optA B d n s i) ^ (2 * s) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hAk_pos : 0 < optA B d n s k :=
    lt_of_lt_of_le zero_lt_one (one_le_optA hB d hn hs0 hs1 k)
  have hα_pos : ∀ j, 0 < optAlpha B d n s j := fun j ↦
    lt_of_lt_of_le zero_lt_one (one_le_optAlpha hB d hn hs0 hs1 j)
  have hAk_eq : optAlpha B d n s (k - 1) = optAlpha B d n s k / optA B d n s k := by
    rw [optA_apply]; field_simp [(hα_pos (k - 1)).ne', (hα_pos k).ne']
  have heq_pot :
      (optAlpha B d n s (k - 1) ^ (1 - s) * optAlpha B d n s k ^ (-s)) =
        (optAlpha B d n s 1 ^ (-s)) ^ (k : ℝ) := by
    have hL :
        (optAlpha B d n s (k - 1) ^ (1 - s) * optAlpha B d n s k ^ (-s)) =
          (potTerm B d n s (fun j ↦ optAlpha B d n s (j.1 + 1)) k) ^ (k : ℝ) := by
      rw [potTerm_apply, extAlpha_optAlpha_eq B d hn hs0 hs1 (by omega),
        extAlpha_optAlpha_eq B d hn hs0 hs1 hkn, ← Real.rpow_mul (mul_nonneg
          (Real.rpow_nonneg (hα_pos (k - 1)).le _) (Real.rpow_nonneg (hα_pos k).le _)),
        inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
    have hR :
        potTerm B d n s (fun j ↦ optAlpha B d n s (j.1 + 1)) 1 = optAlpha B d n s 1 ^ (-s) := by
      rw [potTerm_apply, Nat.sub_self, extAlpha_zero, Real.one_rpow, one_mul,
        extAlpha_optAlpha_eq B d hn hs0 hs1 hn, Nat.cast_one, inv_one, Real.rpow_one]
    rw [hL, potTerm_optAlpha_eq hB d hn hs0 hs1 hk1 hkn,
      ← potTerm_optAlpha_eq hB d hn hs0 hs1 le_rfl hn, hR]
  rw [prod_optA_eq_optAlpha hB d hn hs0 hs1 k, show optA B d n s 1 = optAlpha B d n s 1 by
    simp [optA_apply]]
  rw [hAk_eq, Real.div_rpow (hα_pos k).le hAk_pos.le,
    ← Real.rpow_mul (hα_pos 1).le] at heq_pot
  have heq' :
      optAlpha B d n s k ^ (1 - 2 * s) / optA B d n s k ^ (1 - s) =
        optAlpha B d n s 1 ^ (-s * (k : ℝ)) := by
    calc
      optAlpha B d n s k ^ (1 - 2 * s) / optA B d n s k ^ (1 - s)
          = (optAlpha B d n s k ^ (1 - s) / optA B d n s k ^ (1 - s)) *
              optAlpha B d n s k ^ (-s) := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add (hα_pos k)]; congr 2; ring
      _ = optAlpha B d n s 1 ^ (-s * (k : ℝ)) := heq_pot
  have hmul := (div_eq_iff (Real.rpow_pos_of_pos hAk_pos (1 - s)).ne').mp heq'
  calc
    optAlpha B d n s k = optAlpha B d n s k ^ (1 - 2 * s + 2 * s) := by
      rw [show (1 - 2 * s + 2 * s : ℝ) = 1 by ring, Real.rpow_one]
    _ = optAlpha B d n s k ^ (1 - 2 * s) * optAlpha B d n s k ^ (2 * s) :=
      Real.rpow_add (hα_pos k) _ _
    _ = optAlpha B d n s 1 ^ (-s * (k : ℝ)) * optA B d n s k ^ (1 - s) *
          optAlpha B d n s k ^ (2 * s) := by rw [hmul]

/-- Corollary `\eqref{cor2}`: `s * log A_{k+1} = s * log A_1 + (1 - s) * log A_k` for
`1 ≤ k < n`. -/
theorem s_mul_log_optA_succ {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    s * Real.log (optA B d n s (k + 1)) =
      s * Real.log (optA B d n s 1) + (1 - s) * Real.log (optA B d n s k) := by
  have hA_pos : ∀ j, 0 < optA B d n s j := fun j ↦
    lt_of_lt_of_le zero_lt_one (one_le_optA hB d hn hs0 hs1 j)
  have hlog_cor : ∀ m, 1 ≤ m → m ≤ n →
      (1 - 2 * s) * Real.log (∏ i ∈ Finset.Icc 1 m, optA B d n s i) =
        -s * (m : ℝ) * Real.log (optA B d n s 1) + (1 - s) * Real.log (optA B d n s m) := by
    intro m hm1 hmn
    have hP_pos : 0 < ∏ i ∈ Finset.Icc 1 m, optA B d n s i :=
      Finset.prod_pos fun i _ ↦ hA_pos i
    have hc := congrArg Real.log (prod_optA_eq_cor1 hB d hn hs0 hs1 hm1 hmn)
    rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos (hA_pos 1) _)
        (Real.rpow_pos_of_pos (hA_pos m) _)).ne' (Real.rpow_pos_of_pos hP_pos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos (hA_pos 1) _).ne'
        (Real.rpow_pos_of_pos (hA_pos m) _).ne',
      Real.log_rpow (hA_pos 1), Real.log_rpow (hA_pos m), Real.log_rpow hP_pos] at hc
    linarith
  have hk_eq := hlog_cor k hk1 hkn.le
  have hk1_eq := hlog_cor (k + 1) (by omega) hkn
  have hP_pos : 0 < ∏ i ∈ Finset.Icc 1 k, optA B d n s i := Finset.prod_pos fun i _ ↦ hA_pos i
  rw [Finset.prod_Icc_succ_top (by omega), Real.log_mul hP_pos.ne' (hA_pos (k + 1)).ne',
    Nat.cast_add, Nat.cast_one] at hk1_eq
  linarith

/-- Step-wise monotonicity `optA B d n s k ≤ optA B d n s (k + 1)` for all `0 < s < 1`
(including `s = 1 / 2`). -/
theorem optA_le_succ {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    optA B d n s k ≤ optA B d n s (k + 1) := by
  have hlog : ∀ m, 1 ≤ m → m < n →
      Real.log (optA B d n s m) ≤ Real.log (optA B d n s (m + 1)) := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro hn1
      have h1 := s_mul_log_optA_succ hB d hn hs0 hs1 le_rfl hn1
      have hle := mul_le_mul_of_nonneg_right hs1.le
        (Real.log_nonneg (one_le_optA hB d hn hs0 hs1 1))
      exact le_of_mul_le_mul_left (by linarith) hs0
    | succ m hm ih =>
      intro hm1n
      have hm_eq := s_mul_log_optA_succ hB d hn hs0 hs1 hm (by omega)
      have hm1_eq := s_mul_log_optA_succ hB d hn hs0 hs1 (by omega) hm1n
      have hle := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0 ≤ 1 - s)
      exact le_of_mul_le_mul_left (by linarith) hs0
  exact (Real.log_le_log_iff (lt_of_lt_of_le zero_lt_one (one_le_optA hB d hn hs0 hs1 k))
    (lt_of_lt_of_le zero_lt_one (one_le_optA hB d hn hs0 hs1 (k + 1)))).mp (hlog k hk1 hkn)

/-- Monotonicity `optA B d n s k₁ ≤ optA B d n s k₂` for `1 ≤ k₁ ≤ k₂ ≤ n`. -/
theorem optA_mono {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (h12 : k₁ ≤ k₂)
    (hk2 : k₂ ≤ n) :
    optA B d n s k₁ ≤ optA B d n s k₂ := by
  induction k₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    exact (ih (by omega)).trans (optA_le_succ hB d hn hs0 hs1 (hk1.trans hm) (by omega))

/-- Corollary `\eqref{cor3}`: closed geometric formula for `log (optA B d n s k)` when
`s ≠ 1 / 2`. -/
theorem log_optA_eq_cor3 {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hs_ne : s ≠ 1 / 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) :
    Real.log (optA B d n s k) =
      (1 / (2 - s⁻¹) - 1 / (2 - s⁻¹) * ((1 - s) / s) ^ k) * Real.log (optA B d n s 1) := by
  set r : ℝ := (1 - s) / s
  have h1r : 2 - s⁻¹ = 1 - r := by dsimp [r]; field_simp [hs0.ne']; ring
  have h1r_ne : 1 - r ≠ 0 := by
    intro h; apply hs_ne
    have : (2 - s⁻¹) * s = 0 := by rw [h1r, h, zero_mul]
    field_simp [hs0.ne'] at this; linarith
  rw [h1r]
  induction k, hk1 using Nat.le_induction with
  | base =>
    have h1 : 1 / (1 - r) - 1 / (1 - r) * r = 1 := by field_simp [h1r_ne]
    rw [pow_one, h1, one_mul]
  | succ m hm ih =>
    have hrec := s_mul_log_optA_succ hB d hn hs0 hs1 hm (by omega)
    have hdiv :
        Real.log (optA B d n s (m + 1)) =
          Real.log (optA B d n s 1) + r * Real.log (optA B d n s m) := by
      have := congrArg (· / s) hrec
      dsimp [r]; field_simp [hs0.ne'] at this ⊢; linarith
    have halg :
        1 + r * (1 / (1 - r) - 1 / (1 - r) * r ^ m) =
          1 / (1 - r) - 1 / (1 - r) * r ^ (m + 1) := by
      rw [pow_succ']; field_simp [h1r_ne]; ring
    rw [hdiv, ih (by omega), show Real.log (optA B d n s 1) +
        r * ((1 / (1 - r) - 1 / (1 - r) * r ^ m) * Real.log (optA B d n s 1)) =
      (1 + r * (1 / (1 - r) - 1 / (1 - r) * r ^ m)) * Real.log (optA B d n s 1) by ring, halg]

/-- Corollary `\eqref{cor4}`: `log (optA B d n s 1) → (2 - s⁻¹) * d * log B` for
`1 / 2 < s < 1`. -/
theorem tendsto_log_optA_one (d : ℕ) {B s : ℝ} (hB : 1 ≤ B) (hs0 : 1 / 2 < s) (hs1 : s < 1) :
    Tendsto (fun n : ℕ ↦ Real.log (optA B d n s 1)) atTop
      (𝓝 ((2 - s⁻¹) * (d : ℝ) * Real.log B)) := by
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hlim :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) * hRec s n / s) * ((d : ℝ) * Real.log B)) atTop
        (𝓝 ((2 - s⁻¹) * (d : ℝ) * Real.log B)) := by
    simpa only [mul_assoc] using (tendsto_mul_hRec_div hs0 hs1).mul_const ((d : ℝ) * Real.log B)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [optA_apply, Nat.sub_self, optAlpha_zero, div_one, optAlpha_of_one_le B d n s le_rfl,
    hRec_one, Real.log_rpow (pow_pos hB0 _), Real.log_pow]
  push_cast; ring

/-! ### Optimal Cantor Approximation Set `F(A) ⊆ E_B` -/

/-- Suitable Cantor approximation set `F(A)` defined by the optimal thresholds `optA B d n s`. -/
def optCantorApproxSet (d t : ℕ) (B s : ℝ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 |
    ∃ᶠ n in atTop,
      ∀ i ∈ Finset.Icc 1 n,
        optA B d n s i ^ n ≤ (cfDigit x (i * linearGap d t n) : ℝ) ∧
          (cfDigit x (i * linearGap d t n) : ℝ) ≤ 2 * optA B d n s i ^ n}

theorem optCantorApproxSet_def (d t : ℕ) (B s : ℝ) :
    optCantorApproxSet d t B s =
      {x ∈ Ico (0 : ℝ) 1 |
        ∃ᶠ n in atTop,
          ∀ i ∈ Finset.Icc 1 n,
            optA B d n s i ^ n ≤ (cfDigit x (i * linearGap d t n) : ℝ) ∧
              (cfDigit x (i * linearGap d t n) : ℝ) ≤ 2 * optA B d n s i ^ n} := by rfl

theorem mem_optCantorApproxSet_iff {d t : ℕ} {B s x : ℝ} :
    x ∈ optCantorApproxSet d t B s ↔
      x ∈ Ico (0 : ℝ) 1 ∧
        ∃ᶠ n in atTop,
          ∀ i ∈ Finset.Icc 1 n,
            optA B d n s i ^ n ≤ (cfDigit x (i * linearGap d t n) : ℝ) ∧
              (cfDigit x (i * linearGap d t n) : ℝ) ≤ 2 * optA B d n s i ^ n := by rfl

/-- Every point of `optCantorApproxSet d t B s` lies in `[0, 1)`. -/
theorem optCantorApproxSet_subset_Ico (d t : ℕ) (B s : ℝ) :
    optCantorApproxSet d t B s ⊆ Ico (0 : ℝ) 1 := fun _ hx ↦ hx.1

/-- Inclusion `F(A) ⊆ E_B` (`optCantorApproxSet d t B s ⊆ constBaseSet d t B`). -/
theorem optCantorApproxSet_subset_constBaseSet (d t : ℕ) {B s : ℝ} (hB : 1 ≤ B)
    (hs0 : 0 < s) (hs1 : s < 1) :
    optCantorApproxSet d t B s ⊆ constBaseSet d t B := by
  intro x hx
  rw [mem_optCantorApproxSet_iff] at hx
  rw [mem_constBaseSet_iff]
  refine ⟨hx.1, (hx.2.and_eventually (eventually_ge_atTop 2)).mono fun n ⟨hall, hn2⟩ ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hprod :
      ∏ i ∈ Finset.Icc 1 n, optA B d n s i ^ n ≤
        ∏ i ∈ Finset.Icc 1 n, (cfDigit x (i * linearGap d t n) : ℝ) :=
    Finset.prod_le_prod₀
      (fun i _ ↦ pow_nonneg (lt_of_lt_of_le zero_lt_one (one_le_optA hB d hn1 hs0 hs1 i)).le n)
      (fun i hi ↦ (hall i hi).1)
  rw [Finset.prod_pow, prod_optA_eq_pow hB d hn1 hs0 hs1, ← pow_mul,
    show d * n * n = d * n ^ 2 by ring] at hprod
  exact hprod

end Papers.arxiv_2309_00353
