module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe, Dan Lascu, "Hausdorff
   dimension of exceptional sets arising in $\theta$-expansions", arXiv:2309.12662 (v1),
   https://arxiv.org/abs/2309.12662v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12662.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Metric, Continuant, and Möbius Properties of $\theta$-Expansions

This module formalizes (`arXiv:2309.12662v1`):
1. The Hölder Hausdorff dimension inequality `holder_dimH_image_le` and
   `holder_dimH_image_le_Ico`.
2. Right-end recurrences, positivity, Cassini's determinant identity, linear and exponential
   growth bounds `convDen_ge_theta`, `convDen_ge_div_two_mul_theta_sq`, `convDen_ge_pow`, and
   single-digit deletion bounds `convDen_div_eraseIdx_bounds`.
3. Möbius tail evaluation `finThetaEvalReal`, digit recovery `digit_finThetaEvalReal_of_mem_Ioo`,
   and interval characterizations `mem_cylinderOpen_iff`, `mem_cylinderClosed_iff`, and
   `mem_cylinderHalfOpen_iff`.

## Main declarations

- `Papers.arxiv_2309_12662.holder_dimH_image_le`,
  `Papers.arxiv_2309_12662.holder_dimH_image_le_Ico`: Hölder Hausdorff dimension bounds.
- `Papers.arxiv_2309_12662.convDen_append_singleton`,
  `Papers.arxiv_2309_12662.convNum_append_singleton`,
  `Papers.arxiv_2309_12662.convDen_pos`, `Papers.arxiv_2309_12662.convDenPrev_nonneg`,
  `Papers.arxiv_2309_12662.convDenPrev_le_theta_mul_convDen`,
  `Papers.arxiv_2309_12662.convNum_nonneg`, `Papers.arxiv_2309_12662.convNumPrev_nonneg`,
  `Papers.arxiv_2309_12662.convNumPrev_mul_convDen_sub`: continuant recurrences, positivity,
  and Cassini determinant identity.
- `Papers.arxiv_2309_12662.convDen_ge_one`,
  `Papers.arxiv_2309_12662.convDen_ge_theta`,
  `Papers.arxiv_2309_12662.convDen_ge_div_two_mul_theta_sq`,
  `Papers.arxiv_2309_12662.convDen_ge_pow`: linear and exponential lower bounds on $q_n$.
- `Papers.arxiv_2309_12662.convDen_eraseIdx_mul_bounds`,
  `Papers.arxiv_2309_12662.convDen_div_eraseIdx_bounds`: single-digit deletion inequalities.
- `Papers.arxiv_2309_12662.finThetaEvalReal`,
  `Papers.arxiv_2309_12662.finThetaEvalReal_mem_Ioo`,
  `Papers.arxiv_2309_12662.finThetaEvalReal_zero_mem_Ioc`,
  `Papers.arxiv_2309_12662.finThetaEvalReal_zero_mem_Ioo_of_last_gt`,
  `Papers.arxiv_2309_12662.finThetaEvalReal_theta_mem_Ioo`,
  `Papers.arxiv_2309_12662.digitOne_gaussBranch`,
  `Papers.arxiv_2309_12662.gaussMap_gaussBranch`,
  `Papers.arxiv_2309_12662.digit_finThetaEvalReal_of_mem_Ioo`,
  `Papers.arxiv_2309_12662.mem_cylinderOpen_iff`,
  `Papers.arxiv_2309_12662.mem_cylinderClosed_iff`,
  `Papers.arxiv_2309_12662.mem_cylinderHalfOpen_iff`: Möbius tail evaluation and fundamental
  interval images.

## Source correspondence

- `main.tex` (`arXiv:2309.12662v1`):
  - Equations `(1.5)`–`(1.8)`: `convDen_append_singleton`, `convNum_append_singleton`,
    `convNumPrev_mul_convDen_sub`, `convDen_ge_theta`, `convDen_ge_div_two_mul_theta_sq`
  - : `holder_dimH_image_le`, `holder_dimH_image_le_Ico`
  - : `convDen_ge_pow`, `convDen_div_eraseIdx_bounds`
  - Equation `(3.1)`: `mem_cylinderOpen_iff`, `mem_cylinderClosed_iff`, `mem_cylinderHalfOpen_iff`

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2309_12662/Cylinders.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2309_12662

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Section 2: Hölder Hausdorff Dimension Lemma -/

/-- **Hölder Hausdorff dimension bound**: if $h : E \to \mathbb{R}$ satisfies
$|h(x) - h(y)| \le C |x - y|^\mu$ for all $x, y \in E$ with $\mu > 0$ and $C \ge 0$, then
$\dim_H(h(E)) \le \frac{1}{\mu} \dim_H(E)$. -/
theorem holder_dimH_image_le {E : Set ℝ} {h : ℝ → ℝ} {μ C : ℝ}
    (hμ : 0 < μ) (hC : 0 ≤ C)
    (hhold : ∀ x ∈ E, ∀ y ∈ E, |h x - h y| ≤ C * |x - y| ^ μ) :
    dimH (h '' E) ≤ ENNReal.ofReal (1 / μ) * dimH E := by
  let C₀ : ℝ≥0 := ⟨C, hC⟩
  let μ₀ : ℝ≥0 := ⟨μ, hμ.le⟩
  have hHolder : HolderOnWith C₀ μ₀ h E := by
    intro x hx y hy
    have hC_coe : (C₀ : ℝ≥0∞) = ENNReal.ofReal C := (ENNReal.ofReal_coe_nnreal (p := C₀)).symm
    have hμ_coe : (μ₀ : ℝ) = μ := rfl
    have h1 : (C₀ : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (μ₀ : ℝ) =
        ENNReal.ofReal (C * dist x y ^ μ) := by
      rw [hC_coe, hμ_coe, ENNReal.ofReal_mul hC, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hμ.le]
    rw [edist_dist, edist_dist, h1]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.dist_eq] using hhold x hx y hy)
  have hle := hHolder.dimH_image_le (show (0 : ℝ≥0) < μ₀ from hμ)
  have hμ_eq : (μ₀ : ℝ≥0∞) = ENNReal.ofReal μ := (ENNReal.ofReal_coe_nnreal).symm
  rw [hμ_eq, div_eq_mul_inv, mul_comm, ← ENNReal.ofReal_inv_of_pos hμ, ← one_div] at hle
  exact hle

/-- Subtype version of `holder_dimH_image_le` for maps $h : [0, 1) \to [0, 1)$ restricted to
$E \subseteq [0, 1)$. -/
theorem holder_dimH_image_le_Ico {E : Set (Set.Ico (0 : ℝ) 1)}
    {h : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} {μ C : ℝ}
    (hμ : 0 < μ) (hC : 0 < C)
    (hhold : ∀ x ∈ E, ∀ y ∈ E, |(h x : ℝ) - (h y : ℝ)| ≤ C * |(x : ℝ) - (y : ℝ)| ^ μ) :
    dimH (((Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) ∘ h) '' E) ≤
      ENNReal.ofReal (1 / μ) * dimH ((Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) '' E) := by
  classical
  let h' : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Ico (0 : ℝ) 1 then (h ⟨x, hx⟩ : ℝ) else 0
  have himg : h' '' ((Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) '' E) =
      ((Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) ∘ h) '' E := by
    ext z
    simp only [Set.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp only [h', x.2, ↓reduceDIte]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, ⟨x, hx, rfl⟩, by simp only [h', x.2, ↓reduceDIte]⟩
  rw [← himg]
  refine holder_dimH_image_le hμ hC.le ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  simp only [h', x.2, y.2, ↓reduceDIte]
  exact hhold x hx y hy

/-! ### Section 3: Continuant Recurrences, Cassini Identity, and Growth Bounds -/

private lemma map_theta_ne_nil {m : ℕ} {l : List ℕ} (hl : l ≠ []) :
    (l.map fun a : ℕ ↦ (a : ℝ) * theta m) ≠ [] := by
  simp [hl]

private lemma map_theta_dropLast (m : ℕ) (l : List ℕ) :
    (l.map fun a : ℕ ↦ (a : ℝ) * theta m).dropLast =
      l.dropLast.map fun a : ℕ ↦ (a : ℝ) * theta m := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton u a _ => simp

/-- Right-end recurrence for `convDen`:
$q_{n+1}(l \mathbin{+\!\!+} [a]) = a\theta \, q_n(l) + q_{n-1}(l)$. -/
theorem convDen_append_singleton (m : ℕ) (l : List ℕ) (a : ℕ) :
    convDen m (l ++ [a]) = (a : ℝ) * theta m * convDen m l + convDenPrev m l := by
  cases l with
  | nil => simp
  | cons b rest =>
    have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
    rw [convDen_def, List.map_append, List.map_singleton,
      GenContFract.continuant_concat (map_theta_ne_nil hne), ← convDen_def,
      map_theta_dropLast, ← convDen_def, convDenPrev_of_ne_nil hne,
      mul_comm (convDen m (b :: rest)) _]

/-- Right-end recurrence for `convNum`:
$p_{n+1}(l \mathbin{+\!\!+} [a]) = a\theta \, p_n(l) + p_{n-1}(l)$. -/
theorem convNum_append_singleton (m : ℕ) (l : List ℕ) (a : ℕ) :
    convNum m (l ++ [a]) = (a : ℝ) * theta m * convNum m l + convNumPrev m l := by
  rcases l with _ | ⟨a₀, rest⟩
  · simp
  · rw [List.cons_append, convNum_cons, convDen_append_singleton, convNum_cons]
    cases rest with
    | nil =>
      rw [convNumPrev_of_ne_nil (List.cons_ne_nil a₀ []), List.dropLast_singleton, convNum_nil]
      simp
    | cons b tl =>
      have hne : b :: tl ≠ [] := List.cons_ne_nil b tl
      rw [convDenPrev_of_ne_nil hne, convNumPrev_of_ne_nil (List.cons_ne_nil a₀ (b :: tl)),
        List.dropLast_cons_of_ne_nil hne, convNum_cons]

/-- Positivity of `convDen m l` when `1 ≤ m` and `∀ a ∈ l, m ≤ a`. -/
theorem convDen_pos {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    0 < convDen m l := by
  rw [convDen_def]
  refine GenContFract.continuant_pos_of_pos fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (lt_of_lt_of_le hm (hl b hb))
  exact mul_pos hb_pos (theta_pos hm)

/-- Nonnegativity of `convDenPrev m l` when `1 ≤ m` and `∀ a ∈ l, m ≤ a`. -/
theorem convDenPrev_nonneg {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    0 ≤ convDenPrev m l := by
  rcases eq_or_ne l [] with rfl | hne
  · simp
  · rw [convDenPrev_of_ne_nil hne]
    exact (convDen_pos hm fun a ha ↦ hl a (List.dropLast_subset l ha)).le

/-- Comparison `convDenPrev m l ≤ theta m * convDen m l` when `1 ≤ m` and `∀ a ∈ l, m ≤ a`. -/
theorem convDenPrev_le_theta_mul_convDen {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) : convDenPrev m l ≤ theta m * convDen m l := by
  rcases l.eq_nil_or_concat with rfl | ⟨u, a, rfl⟩
  · simp [(theta_pos hm).le]
  · rw [List.concat_eq_append] at hl ⊢
    have hu : ∀ b ∈ u, m ≤ b := fun b hb ↦ hl b (List.mem_append_left [a] hb)
    have ha : (m : ℝ) ≤ a := Nat.cast_le.mpr (hl a (List.mem_append_right u List.mem_cons_self))
    have hθ := theta_pos hm
    have hqu := convDen_pos hm hu
    have hqu_prev := convDenPrev_nonneg hm hu
    rw [convDenPrev_append_singleton, convDen_append_singleton]
    have h1 : (theta m)⁻¹ * convDen m u ≤ (a : ℝ) * theta m * convDen m u := by
      rw [← mul_theta_eq_inv hm]
      gcongr
    have h2 : (theta m)⁻¹ * convDen m u ≤ (a : ℝ) * theta m * convDen m u + convDenPrev m u :=
      h1.trans (le_add_of_nonneg_right hqu_prev)
    calc
      convDen m u = theta m * ((theta m)⁻¹ * convDen m u) := by
        rw [mul_inv_cancel_left₀ hθ.ne']
      _ ≤ theta m * ((a : ℝ) * theta m * convDen m u + convDenPrev m u) :=
        mul_le_mul_of_nonneg_left h2 hθ.le

/-- Nonnegativity of `convNum m l` when `1 ≤ m` and `∀ a ∈ l, m ≤ a`. -/
theorem convNum_nonneg {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    0 ≤ convNum m l := by
  cases l with
  | nil => simp
  | cons a rest =>
    rw [convNum_cons]
    exact (convDen_pos hm fun b hb ↦ hl b (List.mem_cons_of_mem a hb)).le

/-- Nonnegativity of `convNumPrev m l` when `1 ≤ m` and `∀ a ∈ l, m ≤ a`. -/
theorem convNumPrev_nonneg {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    0 ≤ convNumPrev m l := by
  rcases eq_or_ne l [] with rfl | hne
  · simp
  · rw [convNumPrev_of_ne_nil hne]
    exact convNum_nonneg hm fun b hb ↦ hl b (List.dropLast_subset l hb)

/-- **Cassini determinant identity**:
$p_{n-1} q_n - p_n q_{n-1} = (-1)^n$ for any finite digit list $l$ of length $n$. -/
theorem convNumPrev_mul_convDen_sub (m : ℕ) (l : List ℕ) :
    convNumPrev m l * convDen m l - convNum m l * convDenPrev m l = (-1 : ℝ) ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    rw [List.length_append, List.length_singleton, pow_succ,
      convNumPrev_append_singleton, convDenPrev_append_singleton,
      convNum_append_singleton, convDen_append_singleton]
    linear_combination -ih

private lemma convDen_append_two_ge {m : ℕ} (hm : 1 ≤ m) (u : List ℕ) {b c : ℕ}
    (hb : m ≤ b) (hc : m ≤ c) (hu : ∀ a ∈ u, m ≤ a) :
    ((m : ℝ) + 1) * convDen m u ≤ convDen m (u ++ [b, c]) := by
  have hsplit : u ++ [b, c] = (u ++ [b]) ++ [c] := by simp
  rw [hsplit, convDen_append_singleton, convDenPrev_append_singleton, convDen_append_singleton]
  have hθ := theta_pos hm
  have hqu := convDen_pos hm hu
  have hqu_prev := convDenPrev_nonneg hm hu
  have hbR : (m : ℝ) ≤ b := Nat.cast_le.mpr hb
  have hcR : (m : ℝ) ≤ c := Nat.cast_le.mpr hc
  have h1 : (m : ℝ) * theta m * convDen m u ≤
      (b : ℝ) * theta m * convDen m u + convDenPrev m u :=
    le_add_of_le_of_nonneg (by gcongr) hqu_prev
  have h2 : (m : ℝ) * theta m * ((m : ℝ) * theta m * convDen m u) ≤
      (c : ℝ) * theta m * ((b : ℝ) * theta m * convDen m u + convDenPrev m u) := by
    refine mul_le_mul (by gcongr) h1 (by positivity) (by positivity)
  have h3 : (m : ℝ) * theta m * ((m : ℝ) * theta m * convDen m u) = (m : ℝ) * convDen m u := by
    calc
      (m : ℝ) * theta m * ((m : ℝ) * theta m * convDen m u) =
          (m : ℝ) * ((m : ℝ) * theta m ^ 2) * convDen m u := by ring
      _ = (m : ℝ) * 1 * convDen m u := by rw [mul_theta_sq hm]
      _ = (m : ℝ) * convDen m u := by ring
  linarith

/-- **Continuant exponential lower bound**: for $1 \le m$ and any nonempty digit list $l$ with
$m \le a$ for all $a \in l$, $q_n(l) \ge (m + 1)^{(n - 1) / 2}$ where $n = |l|$. -/
theorem convDen_ge_pow {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl_ne : l ≠ [])
    (hl : ∀ a ∈ l, m ≤ a) :
    ((m : ℝ) + 1) ^ (((l.length : ℝ) - 1) / 2) ≤ convDen m l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rcases l.eq_nil_or_concat with rfl | ⟨u, c, rfl⟩
    · exact absurd rfl hl_ne
    · rw [List.concat_eq_append] at hl_ne hl hn ⊢
      rcases u.eq_nil_or_concat with rfl | ⟨v, b, rfl⟩
      · rw [List.nil_append] at hl hn ⊢
        rw [← hn, List.length_singleton, Nat.cast_one, sub_self, zero_div, Real.rpow_zero,
          convDen_singleton]
        have hcR : (m : ℝ) ≤ c := Nat.cast_le.mpr (hl c List.mem_cons_self)
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hsqrt : (1 : ℝ) ≤ Real.sqrt m := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hm)
        have hmul_m : Real.sqrt m = (m : ℝ) * theta m := by
          calc
            Real.sqrt m = Real.sqrt m * (Real.sqrt m * (Real.sqrt m)⁻¹) := by
              rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hm_pos).ne', mul_one]
            _ = (Real.sqrt m * Real.sqrt m) * (Real.sqrt m)⁻¹ := by ring
            _ = (m : ℝ) * theta m := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg m), theta_def]
        exact hsqrt.trans (hmul_m ▸ mul_le_mul_of_nonneg_right hcR (theta_pos hm).le)
      · rw [List.concat_eq_append] at hl_ne hl hn ⊢
        have hvc : v ++ [b] ++ [c] = v ++ [b, c] := by simp
        have hvb : ∀ a ∈ v, m ≤ a := fun a ha ↦ hl a (by simp [ha])
        have hb : m ≤ b := hl b (by simp)
        have hc : m ≤ c := hl c (by simp)
        have hstep := convDen_append_two_ge hm v hb hc hvb
        rw [← hvc] at hstep
        rcases eq_or_ne v [] with rfl | hv_ne
        · rw [List.nil_append] at hstep hn ⊢
          rw [← hn]
          simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
            Nat.reduceAdd, Nat.cast_ofNat]
          have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
          calc
            ((m : ℝ) + 1) ^ (((2 : ℝ) - 1) / 2) ≤ ((m : ℝ) + 1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
            _ = (m : ℝ) + 1 := Real.rpow_one _
            _ ≤ convDen m [b, c] := by simpa using hstep
        · have hv_len : v.length < n := by
            rw [← hn, hvc]
            simp
          have hih := ih v.length hv_len hv_ne hvb rfl
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hexp : (((v ++ [b] ++ [c]).length : ℝ) - 1) / 2 =
              1 + (((v.length : ℝ) - 1) / 2) := by
            simp only [List.length_append, List.length_singleton]
            push_cast
            ring
          rw [← hn, hexp, Real.rpow_add hm1_pos, Real.rpow_one]
          exact (mul_le_mul_of_nonneg_left hih hm1_pos.le).trans hstep

/-- Uniform unit lower bound `1 ≤ convDen m l` when `1 ≤ m` and `∀ a ∈ l, m ≤ a`. -/
theorem convDen_ge_one {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    1 ≤ convDen m l := by
  rcases eq_or_ne l [] with rfl | hl_ne
  · simp
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      linarith
    have hnn : 0 ≤ ((l.length : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ l.length := Nat.one_le_cast.mpr (List.length_pos_of_ne_nil hl_ne)
      linarith
    exact (Real.one_le_rpow hm1 hnn).trans (convDen_ge_pow hm hl_ne hl)

/-- Lower bound `theta m ≤ convDen m l` for any digit list `l` with `∀ a ∈ l, m ≤ a`. -/
theorem convDen_ge_theta {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) :
    theta m ≤ convDen m l :=
  (theta_le_one hm).trans (convDen_ge_one hm hl)

/-- Linear lower bound $q_n(l) \ge \lfloor n / 2 \rfloor \theta^2$ for any digit list $l$ of
length $n$ with $m \le a$ for all $a \in l$. -/
theorem convDen_ge_div_two_mul_theta_sq {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) :
    ((l.length / 2 : ℕ) : ℝ) * theta m ^ 2 ≤ convDen m l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    rcases l.eq_nil_or_concat with rfl | ⟨u, c, rfl⟩
    · rw [← hn]
      simp
    · rw [List.concat_eq_append] at hl hn ⊢
      rcases u.eq_nil_or_concat with rfl | ⟨v, b, rfl⟩
      · rw [← hn]
        have hc_pos : 0 ≤ (c : ℝ) * theta m := by
          have hcR : (0 : ℝ) ≤ c := Nat.cast_nonneg c
          exact mul_nonneg hcR (theta_pos hm).le
        simpa using hc_pos
      · rw [List.concat_eq_append] at hl hn ⊢
        have hvc : v ++ [b] ++ [c] = v ++ [b, c] := by simp
        have hvb : ∀ a ∈ v, m ≤ a := fun a ha ↦ hl a (by simp [ha])
        have hb : m ≤ b := hl b (by simp)
        have hc : m ≤ c := hl c (by simp)
        have hstep := convDen_append_two_ge hm v hb hc hvb
        rw [← hvc] at hstep
        have hv_len : v.length < n := by
          rw [← hn, hvc]
          simp
        have hih := ih v.length hv_len hvb rfl
        have hv1 : 1 ≤ convDen m v := convDen_ge_one hm hvb
        have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
        have hθ1 : theta m ^ 2 ≤ 1 := by
          have hθ_le := theta_le_one hm
          have hθ_nn := (theta_pos hm).le
          nlinarith
        have hlen_div : (v ++ [b] ++ [c]).length / 2 = v.length / 2 + 1 := by
          rw [hvc, List.length_append, List.length_cons, List.length_singleton]
          omega
        rw [← hn, hlen_div]
        push_cast
        nlinarith

private lemma convDen_insert_bounds_aux {m : ℕ} (hm : 1 ≤ m) (u : List ℕ)
    (hu : ∀ x ∈ u, m ≤ x) {a : ℕ} (ha : m ≤ a) :
    ∀ v : List ℕ, (∀ x ∈ v, m ≤ x) →
      ((a : ℝ) + m) * theta m / 2 * convDen m (u ++ v) ≤ convDen m (u ++ a :: v) ∧
        convDen m (u ++ a :: v) ≤ ((a : ℝ) + m) * theta m * convDen m (u ++ v) := by
  intro v hv
  induction hlen : v.length using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    have hθ := theta_pos hm
    have haR : (m : ℝ) ≤ a := Nat.cast_le.mpr ha
    have hA : 0 < convDen m u := convDen_pos hm hu
    have hA'0 : 0 ≤ convDenPrev m u := convDenPrev_nonneg hm hu
    have hA'θ : convDenPrev m u ≤ theta m * convDen m u := convDenPrev_le_theta_mul_convDen hm hu
    rcases v.eq_nil_or_concat with rfl | ⟨w, e, rfl⟩
    · simp only [List.append_nil]
      rw [convDen_append_singleton]
      have hup : ((a : ℝ) * theta m * convDen m u + convDenPrev m u) ≤
          ((a : ℝ) + m) * theta m * convDen m u := by
        have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
        have hθm : theta m ≤ (m : ℝ) * theta m := le_mul_of_one_le_left hθ.le hm1
        nlinarith
      have hlo : ((a : ℝ) + m) * theta m / 2 * convDen m u ≤
          (a : ℝ) * theta m * convDen m u + convDenPrev m u := by
        nlinarith
      exact ⟨hlo, hup⟩
    · rw [List.concat_eq_append] at hv hlen ⊢
      rcases w.eq_nil_or_concat with rfl | ⟨z, d, rfl⟩
      · simp only [List.nil_append] at hv ⊢
        have he : m ≤ e := hv e List.mem_cons_self
        have heR : (m : ℝ) ≤ e := Nat.cast_le.mpr he
        have hnum : convDen m (u ++ [a, e]) =
            ((a : ℝ) * e * theta m ^ 2 + 1) * convDen m u +
              (e : ℝ) * theta m * convDenPrev m u := by
          have h1 : u ++ [a, e] = (u ++ [a]) ++ [e] := by simp
          rw [h1, convDen_append_singleton, convDenPrev_append_singleton, convDen_append_singleton]
          ring
        have hden : convDen m (u ++ [e]) = (e : ℝ) * theta m * convDen m u + convDenPrev m u :=
          convDen_append_singleton m u e
        rw [hnum, hden]
        have hup :
            ((a : ℝ) * e * theta m ^ 2 + 1) * convDen m u +
              (e : ℝ) * theta m * convDenPrev m u ≤
            ((a : ℝ) + m) * theta m *
              ((e : ℝ) * theta m * convDen m u + convDenPrev m u) := by
          have hsq : (m : ℝ) * theta m ^ 2 = 1 := mul_theta_sq hm
          have hme1 : 0 ≤ ((m : ℝ) * e * theta m ^ 2 - 1) * convDen m u := by
            have hme : (1 : ℝ) ≤ (m : ℝ) * e * theta m ^ 2 := by
              calc
                (1 : ℝ) = (m : ℝ) * theta m ^ 2 := hsq.symm
                _ = (m : ℝ) * 1 * theta m ^ 2 := by ring
                _ ≤ (m : ℝ) * e * theta m ^ 2 := by
                  gcongr
                  exact Nat.one_le_cast.mpr (le_trans hm he)
            exact mul_nonneg (sub_nonneg.mpr hme) hA.le
          have hcomb :
              0 ≤ ((m : ℝ) * e * theta m ^ 2 - 1) * convDen m u +
                ((a : ℝ) + m - e) * theta m * convDenPrev m u := by
            rcases le_total 0 ((a : ℝ) + m - e) with hpos | hneg
            · linarith [mul_nonneg (mul_nonneg hpos hθ.le) hA'0]
            · have hmul : ((a : ℝ) + m - e) * theta m * (theta m * convDen m u) ≤
                  ((a : ℝ) + m - e) * theta m * convDenPrev m u :=
                mul_le_mul_of_nonpos_left hA'θ (mul_nonpos_of_nonpos_of_nonneg hneg hθ.le)
              have h1θ2 : 0 ≤ 1 - theta m ^ 2 := by
                have hθ1 := theta_le_one hm
                nlinarith [hθ.le]
              have hexpand :
                  ((m : ℝ) * e * theta m ^ 2 - 1) * convDen m u +
                    ((a : ℝ) + m - e) * theta m * (theta m * convDen m u) =
                  ((e : ℝ) * (1 - theta m ^ 2) + (a : ℝ) * theta m ^ 2) * convDen m u := by
                linear_combination (e + 1) * convDen m u * hsq
              have hnonneg2 :
                  0 ≤ ((e : ℝ) * (1 - theta m ^ 2) + (a : ℝ) * theta m ^ 2) * convDen m u := by
                positivity
              linarith
          linarith
        have hlo : ((a : ℝ) + m) * theta m / 2 *
              ((e : ℝ) * theta m * convDen m u + convDenPrev m u) ≤
            ((a : ℝ) * e * theta m ^ 2 + 1) * convDen m u +
              (e : ℝ) * theta m * convDenPrev m u := by
          have hden_le : (e : ℝ) * theta m * convDen m u + convDenPrev m u ≤
              ((e : ℝ) + 1) * theta m * convDen m u := by linarith
          have haθ : (1 : ℝ) ≤ (a : ℝ) * theta m ^ 2 := by
            rw [← mul_theta_sq hm]
            exact mul_le_mul_of_nonneg_right haR (sq_nonneg _)
          have he1 : (1 : ℝ) ≤ (e : ℝ) := Nat.one_le_cast.mpr (le_trans hm he)
          have hpoly : ((a : ℝ) + m) * theta m / 2 * (((e : ℝ) + 1) * theta m) ≤
              (a : ℝ) * e * theta m ^ 2 + 1 := by
            have hdiff : (a : ℝ) * e * theta m ^ 2 + 1 -
                ((a : ℝ) + m) * theta m / 2 * (((e : ℝ) + 1) * theta m) =
                ((a : ℝ) * theta m ^ 2 - 1) * ((e : ℝ) - 1) / 2 := by
              have hsq : (m : ℝ) * theta m ^ 2 = 1 := mul_theta_sq hm
              linear_combination -(e + 1) / 2 * hsq
            have hnonneg : 0 ≤ ((a : ℝ) * theta m ^ 2 - 1) * ((e : ℝ) - 1) / 2 :=
              div_nonneg (mul_nonneg (sub_nonneg.mpr haθ) (sub_nonneg.mpr he1)) (by norm_num)
            linarith
          have hmain : ((a : ℝ) + m) * theta m / 2 *
                ((e : ℝ) * theta m * convDen m u + convDenPrev m u) ≤
              ((a : ℝ) * e * theta m ^ 2 + 1) * convDen m u := by
            calc
              ((a : ℝ) + m) * theta m / 2 * ((e : ℝ) * theta m * convDen m u + convDenPrev m u) ≤
                  ((a : ℝ) + m) * theta m / 2 * (((e : ℝ) + 1) * theta m * convDen m u) :=
                mul_le_mul_of_nonneg_left hden_le (by positivity)
              _ = (((a : ℝ) + m) * theta m / 2 * (((e : ℝ) + 1) * theta m)) * convDen m u := by ring
              _ ≤ ((a : ℝ) * e * theta m ^ 2 + 1) * convDen m u :=
                mul_le_mul_of_nonneg_right hpoly hA.le
          exact hmain.trans (le_add_of_nonneg_right (by positivity))
        exact ⟨hlo, hup⟩
      · rw [List.concat_eq_append] at hv hlen ⊢
        set v₁ := z ++ [d]
        have hv₁_len : v₁.length < n := by
          rw [← hlen]
          simp [v₁]
        have hv₀_len : z.length < n := by
          have hlen1 : v₁.length = z.length + 1 := by simp [v₁]
          omega
        have hv₁_mem : ∀ x ∈ v₁, m ≤ x := fun x hx ↦ hv x (by simp [hx])
        have hv₀_mem : ∀ x ∈ z, m ≤ x := fun x hx ↦ hv x (by simp [v₁, hx])
        have he : m ≤ e := hv e (by simp)
        obtain ⟨hlo₁, hup₁⟩ := ih v₁.length hv₁_len v₁ hv₁_mem rfl
        obtain ⟨hlo₀, hup₀⟩ := ih z.length hv₀_len z hv₀_mem rfl
        have hnum_eq : convDen m (u ++ a :: (z ++ [d] ++ [e])) =
            (e : ℝ) * theta m * convDen m (u ++ a :: v₁) + convDen m (u ++ a :: z) := by
          have h1 : u ++ a :: (z ++ [d] ++ [e]) = (u ++ a :: v₁) ++ [e] := by simp [v₁]
          have h2 : (u ++ a :: v₁).dropLast = u ++ a :: z := by
            have h2' : u ++ a :: v₁ = (u ++ a :: z) ++ [d] := by simp [v₁]
            rw [h2', List.dropLast_append_of_ne_nil (List.cons_ne_nil d []),
              List.dropLast_singleton, List.append_nil]
          rw [h1, convDen_append_singleton,
            convDenPrev_of_ne_nil (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil a v₁)),
            h2]
        have hden_eq : convDen m (u ++ (z ++ [d] ++ [e])) =
            (e : ℝ) * theta m * convDen m (u ++ v₁) + convDen m (u ++ z) := by
          have h1 : u ++ (z ++ [d] ++ [e]) = (u ++ v₁) ++ [e] := by simp [v₁]
          have h2 : (u ++ v₁).dropLast = u ++ z := by
            have h2' : u ++ v₁ = (u ++ z) ++ [d] := by simp [v₁]
            rw [h2', List.dropLast_append_of_ne_nil (List.cons_ne_nil d []),
              List.dropLast_singleton, List.append_nil]
          rw [h1, convDen_append_singleton,
            convDenPrev_of_ne_nil (List.append_ne_nil_of_right_ne_nil u (by simp [v₁])),
            h2]
        rw [hnum_eq, hden_eq]
        have heθ : 0 ≤ (e : ℝ) * theta m := by positivity
        constructor <;> nlinarith

/-- Division-free single-digit deletion bounds:
$\frac{(l[k] + m)\theta}{2} q_{n-1}(l.\mathrm{eraseIdx}\, k) \le q_n(l) \le
(l[k] + m)\theta \, q_{n-1}(l.\mathrm{eraseIdx}\, k)$. -/
theorem convDen_eraseIdx_mul_bounds {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) {k : ℕ} (hk : k < l.length) :
    ((l[k] : ℝ) + m) * theta m / 2 * convDen m (l.eraseIdx k) ≤ convDen m l ∧
      convDen m l ≤ ((l[k] : ℝ) + m) * theta m * convDen m (l.eraseIdx k) := by
  have hsplit : l = l.take k ++ l[k] :: l.drop (k + 1) :=
    (List.take_append_drop k l).symm.trans (by rw [List.drop_eq_getElem_cons hk])
  have herase : l.eraseIdx k = l.take k ++ l.drop (k + 1) :=
    List.eraseIdx_eq_take_drop_succ l k
  have htake : ∀ x ∈ l.take k, m ≤ x := fun x hx ↦ hl x (List.take_subset k l hx)
  have hdrop : ∀ x ∈ l.drop (k + 1), m ≤ x := fun x hx ↦ hl x (List.drop_subset (k + 1) l hx)
  have ha : m ≤ l[k] := hl l[k] (List.getElem_mem hk)
  conv_lhs => rhs; rw [hsplit]
  conv_rhs => lhs; rw [hsplit]
  rw [herase]
  exact convDen_insert_bounds_aux hm (l.take k) htake ha (l.drop (k + 1)) hdrop

/-- **Continuant single-digit deletion bounds**: for $1 \le m$, any digit list $l$ with $m \le a$
for all $a \in l$, and any index $k < |l|$,
$\frac{(l[k] + m)\theta}{2} \le \frac{q_n(l)}{q_{n-1}(l.\mathrm{eraseIdx}\, k)}
\le (l[k] + m)\theta$. -/
theorem convDen_div_eraseIdx_bounds {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) {k : ℕ} (hk : k < l.length) :
    ((l[k] : ℝ) + m) * theta m / 2 ≤ convDen m l / convDen m (l.eraseIdx k) ∧
      convDen m l / convDen m (l.eraseIdx k) ≤ ((l[k] : ℝ) + m) * theta m := by
  obtain ⟨hlo, hup⟩ := convDen_eraseIdx_mul_bounds hm hl hk
  have hden_pos : 0 < convDen m (l.eraseIdx k) :=
    convDen_pos hm fun x hx ↦ hl x (List.eraseIdx_subset hx)
  exact ⟨(le_div_iff₀ hden_pos).mpr hlo, (div_le_iff₀ hden_pos).mpr hup⟩

/-! ### Section 3: Fundamental Intervals, Endpoints, and Exact Diameters -/

/-- Möbius tail evaluation `[a₁θ; a₂θ, …, aₙθ + t]` for a digit list `l` and tail `t`. -/
noncomputable def finThetaEvalReal (m : ℕ) (l : List ℕ) (t : ℝ) : ℝ :=
  (l.map fun a : ℕ ↦ (a : ℝ) * theta m).foldr GenContFract.gaussBranch t

/-- Defining equation for `finThetaEvalReal`. -/
theorem finThetaEvalReal_def (m : ℕ) (l : List ℕ) (t : ℝ) :
    finThetaEvalReal m l t =
      (l.map fun a : ℕ ↦ (a : ℝ) * theta m).foldr GenContFract.gaussBranch t :=
  rfl

@[simp]
theorem finThetaEvalReal_nil (m : ℕ) (t : ℝ) : finThetaEvalReal m [] t = t := by
  simp [finThetaEvalReal_def]

@[simp]
theorem finThetaEvalReal_cons (m a : ℕ) (rest : List ℕ) (t : ℝ) :
    finThetaEvalReal m (a :: rest) t =
      ((a : ℝ) * theta m + finThetaEvalReal m rest t)⁻¹ := by
  simp [finThetaEvalReal_def, GenContFract.gaussBranch_eq_inv]

/-- Exact Möbius fraction formula for `finThetaEvalReal m l t` when `1 ≤ m`, `∀ a ∈ l, m ≤ a`,
and `0 ≤ t`. -/
theorem finThetaEvalReal_eq_div {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    finThetaEvalReal m l t =
      (convNum m l + t * convNumPrev m l) / (convDen m l + t * convDenPrev m l) := by
  induction l using List.reverseRecOn generalizing t with
  | nil => simp
  | append_singleton u a ih =>
    have hl' : ∀ b ∈ u ++ [a], m ≤ b := by simpa [List.concat_eq_append] using hl
    have hu : ∀ b ∈ u, m ≤ b := fun b hb ↦ hl' b (List.mem_append_left [a] hb)
    have ha : m ≤ a := hl' a (by simp)
    have hθ := theta_pos hm
    have ha_pos : 0 < (a : ℝ) * theta m := mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hm ha)) hθ
    have hden_pos : 0 < (a : ℝ) * theta m + t := add_pos_of_pos_of_nonneg ha_pos ht
    have happ : finThetaEvalReal m (u ++ [a]) t =
        finThetaEvalReal m u ((a : ℝ) * theta m + t)⁻¹ := by
      simp only [finThetaEvalReal_def, List.map_append, List.foldr_append, List.map_cons,
        List.map_nil, List.foldr_cons, List.foldr_nil, GenContFract.gaussBranch_eq_inv]
    rw [happ, ih hu (inv_nonneg.mpr hden_pos.le), convNum_append_singleton,
      convDen_append_singleton, convNumPrev_append_singleton, convDenPrev_append_singleton]
    field_simp [hden_pos.ne']
    ring

/-- Exact difference formula for `finThetaEvalReal m l s - finThetaEvalReal m l t`. -/
theorem finThetaEvalReal_sub {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    finThetaEvalReal m l s - finThetaEvalReal m l t =
      (-1 : ℝ) ^ l.length * (s - t) /
        ((convDen m l + s * convDenPrev m l) * (convDen m l + t * convDenPrev m l)) := by
  rw [finThetaEvalReal_eq_div hm hl hs, finThetaEvalReal_eq_div hm hl ht]
  have hq := convDen_pos hm hl
  have hqp := convDenPrev_nonneg hm hl
  have hds : convDen m l + s * convDenPrev m l ≠ 0 := by positivity
  have hdt : convDen m l + t * convDenPrev m l ≠ 0 := by positivity
  rw [div_sub_div _ _ hds hdt]
  congr 1
  have hcas := convNumPrev_mul_convDen_sub m l
  linear_combination (s - t) * hcas

/-- Exact endpoint difference between $\frac{p_n}{q_n}$ and
$\frac{p_n + \theta p_{n-1}}{q_n + \theta q_{n-1}}$. -/
theorem convNum_div_convDen_sub_shift {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) :
    convNum m l / convDen m l -
        (convNum m l + theta m * convNumPrev m l) /
          (convDen m l + theta m * convDenPrev m l) =
      (-1 : ℝ) ^ (l.length + 1) * theta m /
        (convDen m l * (convDen m l + theta m * convDenPrev m l)) := by
  have hθ := theta_pos hm
  have hsub := finThetaEvalReal_sub hm hl le_rfl hθ.le
  rw [finThetaEvalReal_eq_div hm hl le_rfl, finThetaEvalReal_eq_div hm hl hθ.le] at hsub
  simp only [zero_mul, add_zero, zero_sub, mul_neg] at hsub
  rw [hsub, pow_succ]
  ring

/-- Order of endpoints for `cylinderOpen m l` / `cylinderHalfOpen m l` / `cylinderClosed m l`:
when `Even l.length`, $\frac{p_n}{q_n} < \frac{p_n + \theta p_{n-1}}{q_n + \theta q_{n-1}}$,
and when `Odd l.length`, $\frac{p_n + \theta p_{n-1}}{q_n + \theta q_{n-1}} < \frac{p_n}{q_n}$. -/
theorem cylinder_endpoints_lt {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    (Even l.length →
      convNum m l / convDen m l <
        (convNum m l + theta m * convNumPrev m l) /
          (convDen m l + theta m * convDenPrev m l)) ∧
    (Odd l.length →
      (convNum m l + theta m * convNumPrev m l) /
        (convDen m l + theta m * convDenPrev m l) <
        convNum m l / convDen m l) := by
  have hθ := theta_pos hm
  have hq := convDen_pos hm hl
  have hqp := convDenPrev_nonneg hm hl
  have hden : 0 < convDen m l * (convDen m l + theta m * convDenPrev m l) := by positivity
  have hdiff := convNum_div_convDen_sub_shift hm hl
  constructor
  · intro he
    rw [pow_succ, he.neg_one_pow, one_mul, neg_one_mul] at hdiff
    have hneg : convNum m l / convDen m l -
        (convNum m l + theta m * convNumPrev m l) /
          (convDen m l + theta m * convDenPrev m l) < 0 := by
      rw [hdiff]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hθ) hden
    linarith
  · intro ho
    rw [pow_succ, ho.neg_one_pow, neg_one_mul, neg_neg, one_mul] at hdiff
    have hpos : 0 < convNum m l / convDen m l -
        (convNum m l + theta m * convNumPrev m l) /
          (convDen m l + theta m * convDenPrev m l) := by
      rw [hdiff]
      exact div_pos hθ hden
    linarith

/-- Positivity of `finThetaEvalReal m l y` for nonempty `l` with digits `≥ m` and `0 ≤ y`. -/
theorem finThetaEvalReal_pos {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl_ne : l ≠ [])
    (hl : ∀ a ∈ l, m ≤ a) {y : ℝ} (hy0 : 0 ≤ y) :
    0 < finThetaEvalReal m l y := by
  induction l generalizing y with
  | nil => exact absurd rfl hl_ne
  | cons a rest _ =>
    have ha : m ≤ a := hl a List.mem_cons_self
    have hrest : ∀ b ∈ rest, m ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    have hθ := theta_pos hm
    have haθ : 0 < (a : ℝ) * theta m :=
      mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hm ha)) hθ
    have hpos : ∀ x ∈ rest.map (fun b : ℕ ↦ (b : ℝ) * theta m), 0 < x := by
      rintro x hx
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hm (hrest b hb))) hθ
    have htail : 0 ≤ finThetaEvalReal m rest y := by
      rw [finThetaEvalReal_eq_div hm hrest hy0]
      exact div_nonneg
        (add_nonneg (convNum_nonneg hm hrest) (mul_nonneg hy0 (convNumPrev_nonneg hm hrest)))
        (add_nonneg (convDen_pos hm hrest).le (mul_nonneg hy0 (convDenPrev_nonneg hm hrest)))
    rw [finThetaEvalReal_cons]
    exact inv_pos.mpr (add_pos_of_pos_of_nonneg haθ htail)

/-- Evaluation of `finThetaEvalReal` at tail `0` coincides with `finThetaEval`. -/
theorem finThetaEvalReal_zero_eq (m : ℕ) (l : List ℕ) :
    finThetaEvalReal m l 0 = finThetaEval m l := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih]

/-- Concatenation identity `finThetaEvalReal m (u ++ v) t =
finThetaEvalReal m u (finThetaEvalReal m v t)`. -/
theorem finThetaEvalReal_append (m : ℕ) (u v : List ℕ) (t : ℝ) :
    finThetaEvalReal m (u ++ v) t = finThetaEvalReal m u (finThetaEvalReal m v t) := by
  simp only [finThetaEvalReal_def, List.map_append, List.foldr_append]

/-- Open interval mapping property: `finThetaEvalReal m l` maps `(0, theta m)`
into `(0, theta m)`. -/
theorem finThetaEvalReal_mem_Ioo {m : ℕ} (hm : 1 ≤ m) (l : List ℕ)
    (hl : ∀ a ∈ l, m ≤ a) {y : ℝ} (hy0 : 0 < y) (hyθ : y < theta m) :
    finThetaEvalReal m l y ∈ Set.Ioo 0 (theta m) := by
  induction l generalizing y with
  | nil => exact ⟨hy0, hyθ⟩
  | cons a rest ih =>
    have ha : m ≤ a := hl a List.mem_cons_self
    have hrest : ∀ b ∈ rest, m ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    have ihy := ih hrest hy0 hyθ
    rw [finThetaEvalReal_cons]
    have hθ := theta_pos hm
    have haθ : (m : ℝ) * theta m ≤ (a : ℝ) * theta m :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hθ.le
    have hm_pos : (0 : ℝ) < (m : ℝ) * theta m := mul_pos (Nat.cast_pos.mpr hm) hθ
    have hpos : 0 < (a : ℝ) * theta m + finThetaEvalReal m rest y := by linarith [ihy.1]
    refine ⟨inv_pos.mpr hpos, ?_⟩
    conv_rhs => rw [← inv_mul_theta_eq_theta hm]
    rw [inv_lt_inv₀ hpos hm_pos]
    linarith [ihy.1]

/-- For a nonempty list `l` with digits `≥ m`, `finThetaEvalReal m l 0 ∈ (0, theta m]`. -/
theorem finThetaEvalReal_zero_mem_Ioc {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl_ne : l ≠ [])
    (hl : ∀ a ∈ l, m ≤ a) :
    finThetaEvalReal m l 0 ∈ Set.Ioc 0 (theta m) := by
  refine ⟨finThetaEvalReal_pos hm hl_ne hl le_rfl, ?_⟩
  rcases l with _ | ⟨a, rest⟩
  · exact absurd rfl hl_ne
  · have ha : m ≤ a := hl a List.mem_cons_self
    have hrest : ∀ b ∈ rest, m ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    have hθ := theta_pos hm
    have haθ : (m : ℝ) * theta m ≤ (a : ℝ) * theta m :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hθ.le
    have hm_pos : (0 : ℝ) < (m : ℝ) * theta m := mul_pos (Nat.cast_pos.mpr hm) hθ
    rw [finThetaEvalReal_cons]
    conv_rhs => rw [← inv_mul_theta_eq_theta hm]
    rcases eq_or_ne rest [] with rfl | hrest_ne
    · simp only [finThetaEvalReal_nil, add_zero]
      exact inv_anti₀ hm_pos haθ
    · have hr_pos := finThetaEvalReal_pos hm hrest_ne hrest le_rfl
      exact (inv_lt_inv₀ (by linarith) hm_pos).mpr (by linarith) |>.le

/-- When the last entry of a nonempty list `l` is at least `m + 1`,
`finThetaEvalReal m l 0` lies in the open interval `(0, theta m)`. -/
theorem finThetaEvalReal_zero_mem_Ioo_of_last_gt {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl_ne : l ≠ []) (hl : ∀ a ∈ l, m ≤ a)
    (hlast : m + 1 ≤ l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) zero_lt_one)) :
    finThetaEvalReal m l 0 ∈ Set.Ioo 0 (theta m) := by
  rcases l.eq_nil_or_concat with rfl | ⟨u, a, rfl⟩
  · exact absurd rfl hl_ne
  · have hl' : ∀ b ∈ u ++ [a], m ≤ b := by simpa [List.concat_eq_append] using hl
    have hlast' : m + 1 ≤ a := by simpa [List.concat_eq_append] using hlast
    have hu : ∀ b ∈ u, m ≤ b := fun b hb ↦ hl' b (List.mem_append_left [a] hb)
    rw [List.concat_eq_append, finThetaEvalReal_append, finThetaEvalReal_cons,
      finThetaEvalReal_nil, add_zero]
    have hθ := theta_pos hm
    have hm_pos : (0 : ℝ) < (m : ℝ) * theta m := mul_pos (Nat.cast_pos.mpr hm) hθ
    have ha_pos : 0 < (a : ℝ) * theta m := mul_pos (Nat.cast_pos.mpr (by omega)) hθ
    have haθ : (m : ℝ) * theta m < (a : ℝ) * theta m := by
      have : (m : ℝ) < a := Nat.cast_lt.mpr (by omega)
      exact mul_lt_mul_of_pos_right this hθ
    refine finThetaEvalReal_mem_Ioo hm u hu (inv_pos.mpr ha_pos) ?_
    conv_rhs => rw [← inv_mul_theta_eq_theta hm]
    exact inv_lt_inv₀ ha_pos hm_pos |>.mpr haθ

/-- Trailing boundary shift identity: evaluating `[u; a]` at tail `theta m` equals
evaluating `[u; a + 1]` at tail `0`. -/
theorem finThetaEvalReal_append_singleton_theta (m : ℕ) (u : List ℕ) (a : ℕ) :
    finThetaEvalReal m (u ++ [a]) (theta m) = finThetaEvalReal m (u ++ [a + 1]) 0 := by
  rw [finThetaEvalReal_append, finThetaEvalReal_append]
  congr 1
  simp only [finThetaEvalReal_cons, finThetaEvalReal_nil, Nat.cast_add, Nat.cast_one, add_zero]
  ring_nf

/-- For every nonempty list `l` with digits `≥ m`,
`finThetaEvalReal m l (theta m) ∈ (0, theta m)`. -/
theorem finThetaEvalReal_theta_mem_Ioo {m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hl_ne : l ≠ [])
    (hl : ∀ a ∈ l, m ≤ a) :
    finThetaEvalReal m l (theta m) ∈ Set.Ioo 0 (theta m) := by
  rcases l.eq_nil_or_concat with rfl | ⟨u, a, rfl⟩
  · exact absurd rfl hl_ne
  · have hl' : ∀ b ∈ u ++ [a], m ≤ b := by simpa [List.concat_eq_append] using hl
    have ha : m ≤ a := hl' a (by simp)
    rw [List.concat_eq_append, finThetaEvalReal_append_singleton_theta]
    refine finThetaEvalReal_zero_mem_Ioo_of_last_gt hm
      (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil (a + 1) []))
      (fun b hb ↦ ?_) (by simpa using ha)
    rcases List.mem_append.mp hb with hb | hb
    · exact hl' b (List.mem_append_left [a] hb)
    · rcases List.mem_singleton.mp hb with rfl
      exact Nat.le_succ_of_le ha

/-- First digit of `((a : ℝ) * theta m + y)⁻¹` for `m ≤ a` and `0 ≤ y < theta m`. -/
theorem digitOne_gaussBranch {m a : ℕ} (hm : 1 ≤ m) (ha : m ≤ a) {y : ℝ}
    (hy0 : 0 ≤ y) (hyθ : y < theta m) :
    digitOne m (((a : ℝ) * theta m + y)⁻¹) = (a : ℕ∞) := by
  have hθ := theta_pos hm
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (lt_of_lt_of_le hm ha)
  have hden : 0 < (a : ℝ) * theta m + y := by positivity
  have hinv : ((a : ℝ) * theta m + y)⁻¹ * theta m = (((a : ℝ) * theta m + y) / theta m)⁻¹ := by
    field_simp [hθ.ne']
  have hdiv : ((a : ℝ) * theta m + y) / theta m = (a : ℝ) + y / theta m := by
    field_simp [hθ.ne']
  rw [digitOne_of_ne_zero (inv_ne_zero hden.ne'), hinv, inv_inv, hdiv]
  have hy_nonneg : 0 ≤ y / theta m := div_nonneg hy0 hθ.le
  have hy_lt : y / theta m < 1 := (div_lt_one hθ).mpr hyθ
  have hfloor : ⌊(a : ℝ) + y / theta m⌋ = (a : ℤ) := by
    rw [Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr ⟨hy_nonneg, hy_lt⟩, add_zero]
  rw [hfloor]
  rfl

/-- Generalized Gauss map remainder on `((a : ℝ) * theta m + y)⁻¹` for `m ≤ a` and
`0 ≤ y < theta m`. -/
theorem gaussMap_gaussBranch {m a : ℕ} (hm : 1 ≤ m) (ha : m ≤ a) {y : ℝ}
    (hy0 : 0 ≤ y) (hyθ : y < theta m) :
    gaussMap m (((a : ℝ) * theta m + y)⁻¹) = y := by
  have hθ := theta_pos hm
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (lt_of_lt_of_le hm ha)
  have hden : 0 < (a : ℝ) * theta m + y := by positivity
  have hinv : ((a : ℝ) * theta m + y)⁻¹ * theta m = (((a : ℝ) * theta m + y) / theta m)⁻¹ := by
    field_simp [hθ.ne']
  have hdiv : ((a : ℝ) * theta m + y) / theta m = (a : ℝ) + y / theta m := by
    field_simp [hθ.ne']
  rw [gaussMap_of_ne_zero (inv_ne_zero hden.ne'), inv_inv, hinv, inv_inv, hdiv]
  have hy_nonneg : 0 ≤ y / theta m := div_nonneg hy0 hθ.le
  have hy_lt : y / theta m < 1 := (div_lt_one hθ).mpr hyθ
  have hfloor : ⌊(a : ℝ) + y / theta m⌋ = (a : ℤ) := by
    rw [Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr ⟨hy_nonneg, hy_lt⟩, add_zero]
  rw [hfloor, Int.cast_natCast]
  ring

private lemma gaussMap_iterate_finThetaEvalReal_of_mem_Ioo {m : ℕ} (hm : 1 ≤ m) (l : List ℕ)
    (hl : ∀ a ∈ l, m ≤ a) {y : ℝ} (hy0 : 0 < y) (hyθ : y < theta m) :
    ∀ (i : ℕ), i ≤ l.length →
      (gaussMap m)^[i] (finThetaEvalReal m l y) = finThetaEvalReal m (l.drop i) y := by
  intro i hi
  induction i generalizing l with
  | zero => simp
  | succ k ih =>
    rcases l with _ | ⟨a, rest⟩
    · simp at hi
    · have ha : m ≤ a := hl a List.mem_cons_self
      have hrest : ∀ b ∈ rest, m ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
      have htail := finThetaEvalReal_mem_Ioo hm rest hrest hy0 hyθ
      rw [Function.iterate_succ_apply, finThetaEvalReal_cons,
        gaussMap_gaussBranch hm ha htail.1.le htail.2, List.drop_succ_cons]
      exact ih rest hrest (Nat.le_of_succ_le_succ hi)

/-- Digit recovery for Möbius evaluations `finThetaEvalReal m l y` with `y ∈ (0, theta m)`. -/
theorem digit_finThetaEvalReal_of_mem_Ioo {m : ℕ} (hm : 1 ≤ m) (l : List ℕ)
    (hl : ∀ a ∈ l, m ≤ a) {y : ℝ} (hy0 : 0 < y) (hyθ : y < theta m)
    {i : ℕ} (hi : i < l.length) :
    digit m (i + 1) (finThetaEvalReal m l y) = (l[i] : ℕ∞) := by
  rw [digit_add_one, gaussMap_iterate_finThetaEvalReal_of_mem_Ioo hm l hl hy0 hyθ i hi.le,
    List.drop_eq_getElem_cons hi, finThetaEvalReal_cons]
  have hdrop : ∀ b ∈ l.drop (i + 1), m ≤ b := fun b hb ↦ hl b (List.drop_subset (i + 1) l hb)
  have htail := finThetaEvalReal_mem_Ioo hm (l.drop (i + 1)) hdrop hy0 hyθ
  exact digitOne_gaussBranch hm (hl l[i] (List.getElem_mem hi)) htail.1.le htail.2

/-- Digit recovery for rational endpoints `finThetaEvalReal m l 0` when the terminal digit
satisfies `m + 1 ≤ l[l.length - 1]`. -/
theorem digit_finThetaEvalReal_zero_of_last_gt {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl_ne : l ≠ []) (hl : ∀ a ∈ l, m ≤ a)
    (hlast : m + 1 ≤ l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) zero_lt_one)) :
    ∀ (i : ℕ) (hi : i < l.length),
      digit m (i + 1) (finThetaEvalReal m l 0) = (l[i] : ℕ∞) := by
  rcases l.eq_nil_or_concat with rfl | ⟨u, a, rfl⟩
  · exact absurd rfl hl_ne
  · have hl' : ∀ b ∈ u ++ [a], m ≤ b := by simpa [List.concat_eq_append] using hl
    have hlast' : m + 1 ≤ a := by simpa [List.concat_eq_append] using hlast
    have hu : ∀ b ∈ u, m ≤ b := fun b hb ↦ hl' b (List.mem_append_left [a] hb)
    have hθ := theta_pos hm
    have ha_pos : 0 < (a : ℝ) * theta m := mul_pos (Nat.cast_pos.mpr (by omega)) hθ
    have hyθ : ((a : ℝ) * theta m)⁻¹ < theta m := by
      conv_rhs => rw [← inv_mul_theta_eq_theta hm]
      exact inv_lt_inv₀ ha_pos (mul_pos (Nat.cast_pos.mpr hm) hθ) |>.mpr
        (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) hθ)
    rw [List.concat_eq_append, finThetaEvalReal_append, finThetaEvalReal_cons,
      finThetaEvalReal_nil, add_zero]
    set y := ((a : ℝ) * theta m)⁻¹
    intro i hi
    have hi' : i < u.length + 1 := by simpa using hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hiu | rfl
    · simp only [List.getElem_append_left hiu]
      exact digit_finThetaEvalReal_of_mem_Ioo hm u hu (inv_pos.mpr ha_pos) hyθ hiu
    · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      rw [digit_add_one, gaussMap_iterate_finThetaEvalReal_of_mem_Ioo hm u hu (inv_pos.mpr ha_pos)
        hyθ u.length le_rfl, List.drop_length, finThetaEvalReal_nil]
      simpa [y, add_zero] using digitOne_gaussBranch hm (by omega) (le_rfl : (0 : ℝ) ≤ 0) hθ

private lemma finThetaEvalReal_strictMono_of_even {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) (he : Even l.length) :
    StrictMonoOn (finThetaEvalReal m l) (Set.Ici 0) := by
  intro s hs t ht hst
  rw [Set.mem_Ici] at hs ht
  have hsub := finThetaEvalReal_sub hm hl hs ht
  have hq := convDen_pos hm hl
  have hqp := convDenPrev_nonneg hm hl
  have hden : 0 < (convDen m l + s * convDenPrev m l) * (convDen m l + t * convDenPrev m l) := by
    positivity
  rw [← sub_neg, hsub, he.neg_one_pow, one_mul]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hst) hden

private lemma finThetaEvalReal_strictAnti_of_odd {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) (ho : Odd l.length) :
    StrictAntiOn (finThetaEvalReal m l) (Set.Ici 0) := by
  intro s hs t ht hst
  rw [Set.mem_Ici] at hs ht
  have hsub := finThetaEvalReal_sub hm hl hs ht
  have hq := convDen_pos hm hl
  have hqp := convDenPrev_nonneg hm hl
  have hden : 0 < (convDen m l + s * convDenPrev m l) * (convDen m l + t * convDenPrev m l) := by
    positivity
  rw [← sub_pos, hsub, ho.neg_one_pow, neg_one_mul, neg_sub]
  exact div_pos (sub_pos.mpr hst) hden

private lemma finThetaEvalReal_zero_eq_div {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) :
    finThetaEvalReal m l 0 = convNum m l / convDen m l := by
  rw [finThetaEvalReal_eq_div hm hl le_rfl]
  simp

private lemma finThetaEvalReal_theta_eq_div {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) :
    finThetaEvalReal m l (theta m) =
      (convNum m l + theta m * convNumPrev m l) / (convDen m l + theta m * convDenPrev m l) :=
  finThetaEvalReal_eq_div hm hl (theta_pos hm).le

/-- Image characterization of `cylinderOpen m l` as
`{finThetaEvalReal m l y | y ∈ (0, theta m)}`. -/
theorem mem_cylinderOpen_iff {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) {x : ℝ} :
    x ∈ cylinderOpen m l ↔ ∃ y ∈ Set.Ioo 0 (theta m), x = finThetaEvalReal m l y := by
  have hθ := theta_pos hm
  have hq := convDen_pos hm hl
  have hqp := convDenPrev_nonneg hm hl
  have he0 := finThetaEvalReal_zero_eq_div hm hl
  have heθ := finThetaEvalReal_theta_eq_div hm hl
  constructor
  · intro hx
    rw [cylinderOpen_def] at hx
    rcases Nat.even_or_odd l.length with he | ho
    · simp only [he, ↓reduceIte, Set.mem_Ioo] at hx
      rw [← he0, ← heθ] at hx
      set u := (x * convDen m l - convNum m l) / (convNumPrev m l - x * convDenPrev m l)
      have hcas := convNumPrev_mul_convDen_sub m l
      rw [he.neg_one_pow] at hcas
      have hnum_u : 0 < x * convDen m l - convNum m l := by
        rw [finThetaEvalReal_eq_div hm hl le_rfl] at hx
        simp only [zero_mul, add_zero] at hx
        rw [div_lt_iff₀ hq] at hx
        linarith [hx.1]
      have hden_u : 0 < convNumPrev m l - x * convDenPrev m l := by
        have hpos_den : 0 < convDen m l + theta m * convDenPrev m l := by positivity
        rw [finThetaEvalReal_eq_div hm hl hθ.le, lt_div_iff₀ hpos_den] at hx
        have h1 : x * convDen m l + theta m * (x * convDenPrev m l - convNumPrev m l) <
            convNum m l := by linarith [hx.2]
        have h2 : theta m * (convNumPrev m l - x * convDenPrev m l) >
            x * convDen m l - convNum m l := by linarith
        exact pos_of_mul_pos_right (hnum_u.trans h2) hθ.le
      have hu0 : 0 < u := div_pos hnum_u hden_u
      have huθ : u < theta m := by
        rw [div_lt_iff₀ hden_u]
        have hpos_den : 0 < convDen m l + theta m * convDenPrev m l := by positivity
        rw [finThetaEvalReal_eq_div hm hl hθ.le, lt_div_iff₀ hpos_den] at hx
        linarith [hx.2]
      refine ⟨u, ⟨hu0, huθ⟩, ?_⟩
      rw [finThetaEvalReal_eq_div hm hl hu0.le]
      have hne : convDen m l + u * convDenPrev m l ≠ 0 := by positivity
      refine (eq_div_iff hne).mpr ?_
      simp only [u]
      field_simp [hden_u.ne']
      ring
    · have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
      simp only [hne_ev, ↓reduceIte, Set.mem_Ioo] at hx
      rw [← he0, ← heθ] at hx
      set u := (convNum m l - x * convDen m l) / (x * convDenPrev m l - convNumPrev m l)
      have hcas := convNumPrev_mul_convDen_sub m l
      rw [ho.neg_one_pow] at hcas
      have hnum_u : 0 < convNum m l - x * convDen m l := by
        rw [finThetaEvalReal_eq_div hm hl le_rfl] at hx
        simp only [zero_mul, add_zero] at hx
        rw [lt_div_iff₀ hq] at hx
        linarith [hx.2]
      have hden_u : 0 < x * convDenPrev m l - convNumPrev m l := by
        have hpos_den : 0 < convDen m l + theta m * convDenPrev m l := by positivity
        rw [finThetaEvalReal_eq_div hm hl hθ.le, div_lt_iff₀ hpos_den] at hx
        have h2 : theta m * (x * convDenPrev m l - convNumPrev m l) >
            convNum m l - x * convDen m l := by linarith [hx.1]
        exact pos_of_mul_pos_right (hnum_u.trans h2) hθ.le
      have hu0 : 0 < u := div_pos hnum_u hden_u
      have huθ : u < theta m := by
        rw [div_lt_iff₀ hden_u]
        have hpos_den : 0 < convDen m l + theta m * convDenPrev m l := by positivity
        rw [finThetaEvalReal_eq_div hm hl hθ.le, div_lt_iff₀ hpos_den] at hx
        linarith [hx.1]
      refine ⟨u, ⟨hu0, huθ⟩, ?_⟩
      rw [finThetaEvalReal_eq_div hm hl hu0.le]
      have hne : convDen m l + u * convDenPrev m l ≠ 0 := by positivity
      refine (eq_div_iff hne).mpr ?_
      simp only [u]
      field_simp [hden_u.ne']
      ring
  · rintro ⟨y, ⟨hy0, hyθ⟩, rfl⟩
    rw [cylinderOpen_def]
    rcases Nat.even_or_odd l.length with he | ho
    · simp only [he, ↓reduceIte, Set.mem_Ioo]
      rw [← he0, ← heθ]
      exact ⟨finThetaEvalReal_strictMono_of_even hm hl he le_rfl hy0.le hy0,
        finThetaEvalReal_strictMono_of_even hm hl he hy0.le hθ.le hyθ⟩
    · have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
      simp only [hne_ev, ↓reduceIte, Set.mem_Ioo]
      rw [← he0, ← heθ]
      exact ⟨finThetaEvalReal_strictAnti_of_odd hm hl ho hy0.le hθ.le hyθ,
        finThetaEvalReal_strictAnti_of_odd hm hl ho le_rfl hy0.le hy0⟩

/-- Image characterization of `cylinderClosed m l` as
`{finThetaEvalReal m l y | y ∈ [0, theta m]}`. -/
theorem mem_cylinderClosed_iff {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) {x : ℝ} :
    x ∈ cylinderClosed m l ↔ ∃ y ∈ Set.Icc 0 (theta m), x = finThetaEvalReal m l y := by
  have hθ := theta_pos hm
  have he0 := finThetaEvalReal_zero_eq_div hm hl
  have heθ := finThetaEvalReal_theta_eq_div hm hl
  rw [cylinderClosed_def]
  constructor
  · intro hx
    rcases eq_or_ne x (convNum m l / convDen m l) with rfl | hx1
    · exact ⟨0, ⟨le_rfl, hθ.le⟩, he0.symm⟩
    · rcases eq_or_ne x ((convNum m l + theta m * convNumPrev m l) /
          (convDen m l + theta m * convDenPrev m l)) with rfl | hx2
      · exact ⟨theta m, ⟨hθ.le, le_rfl⟩, heθ.symm⟩
      · have hx_open : x ∈ cylinderOpen m l := by
          rw [cylinderOpen_def]
          rcases Nat.even_or_odd l.length with he | ho
          · simp only [he, ↓reduceIte, Set.mem_Icc] at hx
            simp only [he, ↓reduceIte, Set.mem_Ioo]
            exact ⟨lt_of_le_of_ne hx.1 hx1.symm, lt_of_le_of_ne hx.2 hx2⟩
          · have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
            simp only [hne_ev, ↓reduceIte, Set.mem_Icc] at hx
            simp only [hne_ev, ↓reduceIte, Set.mem_Ioo]
            exact ⟨lt_of_le_of_ne hx.1 hx2.symm, lt_of_le_of_ne hx.2 hx1⟩
        rcases (mem_cylinderOpen_iff hm hl).mp hx_open with ⟨y, hy, rfl⟩
        exact ⟨y, ⟨hy.1.le, hy.2.le⟩, rfl⟩
  · rintro ⟨y, ⟨hy0, hyθ⟩, rfl⟩
    rcases eq_or_lt_of_le hy0 with rfl | hy0'
    · rw [he0]
      rcases Nat.even_or_odd l.length with he | ho
      · simp only [he, ↓reduceIte, Set.mem_Icc]
        exact ⟨le_rfl, (cylinder_endpoints_lt hm hl).1 he |>.le⟩
      · have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
        simp only [hne_ev, ↓reduceIte, Set.mem_Icc]
        exact ⟨(cylinder_endpoints_lt hm hl).2 ho |>.le, le_rfl⟩
    · rcases eq_or_lt_of_le hyθ with rfl | hyθ'
      · rw [heθ]
        rcases Nat.even_or_odd l.length with he | ho
        · simp only [he, ↓reduceIte, Set.mem_Icc]
          exact ⟨(cylinder_endpoints_lt hm hl).1 he |>.le, le_rfl⟩
        · have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
          simp only [hne_ev, ↓reduceIte, Set.mem_Icc]
          exact ⟨le_rfl, (cylinder_endpoints_lt hm hl).2 ho |>.le⟩
      · have hx_open : finThetaEvalReal m l y ∈ cylinderOpen m l :=
          (mem_cylinderOpen_iff hm hl).mpr ⟨y, ⟨hy0', hyθ'⟩, rfl⟩
        rw [cylinderOpen_def] at hx_open
        rcases Nat.even_or_odd l.length with he | ho
        · simp only [he, ↓reduceIte, Set.mem_Ioo] at hx_open
          simp only [he, ↓reduceIte, Set.mem_Icc]
          exact ⟨hx_open.1.le, hx_open.2.le⟩
        · have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
          simp only [hne_ev, ↓reduceIte, Set.mem_Ioo] at hx_open
          simp only [hne_ev, ↓reduceIte, Set.mem_Icc]
          exact ⟨hx_open.1.le, hx_open.2.le⟩

/-- Image characterization of `cylinderHalfOpen m l` as
`{finThetaEvalReal m l y | y ∈ [0, theta m)}`. -/
theorem mem_cylinderHalfOpen_iff {m : ℕ} (hm : 1 ≤ m) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) {x : ℝ} :
    x ∈ cylinderHalfOpen m l ↔ ∃ y ∈ Set.Ico 0 (theta m), x = finThetaEvalReal m l y := by
  have hθ := theta_pos hm
  have he0 := finThetaEvalReal_zero_eq_div hm hl
  rw [cylinderHalfOpen_def]
  constructor
  · intro hx
    rcases eq_or_ne x (convNum m l / convDen m l) with rfl | hx1
    · exact ⟨0, ⟨le_rfl, hθ⟩, he0.symm⟩
    · have hx_open : x ∈ cylinderOpen m l := by
        rw [cylinderOpen_def]
        rcases Nat.even_or_odd l.length with he | ho
        · simp only [he, ↓reduceIte, Set.mem_Ico] at hx
          simp only [he, ↓reduceIte, Set.mem_Ioo]
          exact ⟨lt_of_le_of_ne hx.1 hx1.symm, hx.2⟩
        · have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
          simp only [hne_ev, ↓reduceIte, Set.mem_Ioc] at hx
          simp only [hne_ev, ↓reduceIte, Set.mem_Ioo]
          exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
      rcases (mem_cylinderOpen_iff hm hl).mp hx_open with ⟨y, hy, rfl⟩
      exact ⟨y, ⟨hy.1.le, hy.2⟩, rfl⟩
  · rintro ⟨y, ⟨hy0, hyθ⟩, rfl⟩
    rcases eq_or_lt_of_le hy0 with rfl | hy0'
    · rw [he0]
      rcases Nat.even_or_odd l.length with he | ho
      · simp only [he, ↓reduceIte, Set.mem_Ico]
        exact ⟨le_rfl, (cylinder_endpoints_lt hm hl).1 he⟩
      · have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
        simp only [hne_ev, ↓reduceIte, Set.mem_Ioc]
        exact ⟨(cylinder_endpoints_lt hm hl).2 ho, le_rfl⟩
    · have hx_open : finThetaEvalReal m l y ∈ cylinderOpen m l :=
        (mem_cylinderOpen_iff hm hl).mpr ⟨y, ⟨hy0', hyθ⟩, rfl⟩
      rw [cylinderOpen_def] at hx_open
      rcases Nat.even_or_odd l.length with he | ho
      · simp only [he, ↓reduceIte, Set.mem_Ioo] at hx_open
        simp only [he, ↓reduceIte, Set.mem_Ico]
        exact ⟨hx_open.1.le, hx_open.2⟩
      · have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
        simp only [hne_ev, ↓reduceIte, Set.mem_Ioo] at hx_open
        simp only [hne_ev, ↓reduceIte, Set.mem_Ioc]
        exact ⟨hx_open.1, hx_open.2.le⟩

end Papers.arxiv_2309_12662
