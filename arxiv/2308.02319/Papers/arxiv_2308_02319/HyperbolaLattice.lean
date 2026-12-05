module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Bridges, Kathrin Bringmann, Johann
   Franke, "On the number of irreducible representations of $\mathfrak{su}(3)$",
   arXiv:2308.02319, https://arxiv.org/abs/2308.02319, DOI:
   https://doi.org/10.4064/aa230813-9-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

/-!
# Irreducible $\mathfrak{su}(3)$ Dimension Counting and Hyperbola Lattice Decomposition

This module formalizes the arithmetic function $\varrho(n)$ counting pairs $(j, k) \in
\mathbb{N}_{\ge 1}^2$ with $jk(j + k) / 2 = n$, its lattice-point identity, the symmetric
hyperbola decomposition along $x^{1/3}$, and the simplified hyperbola asymptotic with explicit
quantitative error bound $O(x^{1/3})$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_02319.varrho`: the arithmetic function counting pairs $(j, k) \ge 1$ with
  $jk(j+k)/2 = n$, together with concrete evaluations at $n = 0, 1, 3, 8$.
- `Papers.arxiv_2308_02319.summatory_varrho_eq_card_lattice`,
  `Papers.arxiv_2308_02319.summatory_varrho_eq_card_lattice_real`: lattice-point identities for
  the summatory function of $\varrho$.
- `Papers.arxiv_2308_02319.hyperbolaBound`,
  `Papers.arxiv_2308_02319.summatory_varrho_eq_hyperbola`: symmetric hyperbola decomposition at
  cutoff $x^{1/3}$.
- `Papers.arxiv_2308_02319.abs_summatory_varrho_sub_hyperbola_sum_le`,
  `Papers.arxiv_2308_02319.summatory_varrho_hyperbola_asymptotic`: simplified hyperbola
  asymptotic with explicit bound $5 x^{1/3}$ for $x \ge 1$.
-/

public section

namespace Papers.arxiv_2308_02319

open Asymptotics Filter PaperLib

/-- The arithmetic function $\varrho(n) = \sum_{j, k \ge 1,\, jk(j + k) / 2 = n} 1$ counting the
number of irreducible representations of $\mathfrak{su}(3)$ of dimension $n$. -/
def varrho : ArithmeticFunction ℕ :=
  ⟨fun n ↦ ∑ j ∈ Finset.Icc 1 (2 * n), ∑ k ∈ Finset.Icc 1 (2 * n),
    if j * k * (j + k) / 2 = n then 1 else 0, by simp⟩

/-- Function-level unfolding of `varrho`. -/
theorem varrho_def :
    (varrho : ℕ → ℕ) = fun n ↦ ∑ j ∈ Finset.Icc 1 (2 * n), ∑ k ∈ Finset.Icc 1 (2 * n),
      if j * k * (j + k) / 2 = n then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `varrho`. -/
@[simp]
theorem varrho_apply (n : ℕ) :
    varrho n = ∑ j ∈ Finset.Icc 1 (2 * n), ∑ k ∈ Finset.Icc 1 (2 * n),
      if j * k * (j + k) / 2 = n then 1 else 0 := by
  rfl

/-- `varrho 0 = 0`. -/
theorem varrho_zero : varrho 0 = 0 := by simp

/-- `varrho 1 = 1`, corresponding to $(j, k) = (1, 1)$. -/
theorem varrho_one : varrho 1 = 1 := by
  rw [varrho_apply]
  decide

/-- `varrho 3 = 2`, corresponding to $(j, k) \in \{(1, 2), (2, 1)\}$. -/
theorem varrho_three : varrho 3 = 2 := by
  rw [varrho_apply]
  decide

/-- `varrho 8 = 1`, corresponding to $(j, k) = (2, 2)$. -/
theorem varrho_eight : varrho 8 = 1 := by
  rw [varrho_apply]
  decide

/-- For all natural numbers $j, k$, the product $j k (j + k)$ is even. -/
theorem two_dvd_mul_mul_add (j k : ℕ) : 2 ∣ j * k * (j + k) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.mul_mod j k, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
    simp [hj, hk]

/-- Lattice-point counting identity for the summatory function of $\varrho$:
$\sum_{1 \le n \le x} \varrho(n) = \#\{(j, k) \in [1, 2\lfloor x \rfloor]^2 :
jk(j + k) \le 2\lfloor x \rfloor\}$. -/
theorem summatory_varrho_eq_card_lattice (x : ℝ) :
    ArithmeticFunction.summatory varrho x =
      ((Finset.Icc 1 (2 * ⌊x⌋₊) ×ˢ Finset.Icc 1 (2 * ⌊x⌋₊)).filter
        (fun p ↦ p.1 * p.2 * (p.1 + p.2) ≤ 2 * ⌊x⌋₊)).card := by
  rw [ArithmeticFunction.summatory_apply]
  set N := ⌊x⌋₊
  set S := Finset.Icc 1 (2 * N) ×ˢ Finset.Icc 1 (2 * N)
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      varrho n = ∑ p ∈ S, if p.1 * p.2 * (p.1 + p.2) / 2 = n then 1 else 0 := by
    intro n hn
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [varrho_apply, ← Finset.sum_product']
    refine Finset.sum_subset ?_ ?_
    · exact Finset.product_subset_product (Finset.Icc_subset_Icc_right (by omega))
        (Finset.Icc_subset_Icc_right (by omega))
    · intro p hp hp_not
      simp only [S, Finset.mem_product, Finset.mem_Icc, not_and, not_le] at hp hp_not
      rw [ite_eq_right_iff]
      intro hdiv
      have hmul : p.1 * p.2 * (p.1 + p.2) = 2 * n := by
        calc p.1 * p.2 * (p.1 + p.2) = 2 * (p.1 * p.2 * (p.1 + p.2) / 2) :=
              (Nat.mul_div_cancel' (two_dvd_mul_mul_add p.1 p.2)).symm
          _ = 2 * n := by rw [hdiv]
      have h1 : p.1 ≤ 2 * n := by
        calc p.1 = p.1 * 1 * 1 := by ring
          _ ≤ p.1 * p.2 * (p.1 + p.2) := by
              gcongr
              · exact hp.2.1
              · omega
          _ = 2 * n := hmul
      have h2 : p.2 ≤ 2 * n := by
        calc p.2 = 1 * p.2 * 1 := by ring
          _ ≤ p.1 * p.2 * (p.1 + p.2) := by
              gcongr
              · exact hp.1.1
              · omega
          _ = 2 * n := hmul
      have hnot := hp_not ⟨hp.1.1, h1⟩ hp.2.1
      omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.card_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [S, Finset.mem_product, Finset.mem_Icc] at hp
  rw [Finset.sum_ite_eq]
  split_ifs with hmem hle
  · rfl
  · exfalso
    have hq_le : p.1 * p.2 * (p.1 + p.2) / 2 ≤ N := (Finset.mem_Icc.mp hmem).2
    have hmul : p.1 * p.2 * (p.1 + p.2) = 2 * (p.1 * p.2 * (p.1 + p.2) / 2) :=
      (Nat.mul_div_cancel' (two_dvd_mul_mul_add p.1 p.2)).symm
    omega
  · exfalso
    apply hmem
    rw [Finset.mem_Icc]
    have hprod_ge : 2 ≤ p.1 * p.2 * (p.1 + p.2) := by
      have h1 : 1 ≤ p.1 := hp.1.1
      have h2 : 1 ≤ p.2 := hp.2.1
      calc 2 = 1 * 1 * (1 + 1) := by norm_num
        _ ≤ p.1 * p.2 * (p.1 + p.2) := by gcongr
    have hq_ge : 1 ≤ p.1 * p.2 * (p.1 + p.2) / 2 := Nat.div_pos hprod_ge two_pos
    have hq_le : p.1 * p.2 * (p.1 + p.2) / 2 ≤ N := Nat.div_le_of_le_mul (by omega)
    exact ⟨hq_ge, hq_le⟩
  · rfl

/-- Real-valued lattice-point counting identity for the summatory function of $\varrho$ when
$x \ge 0$: the parity divisibility $2 \mid jk(j+k)$ equates $jk(j+k) \le 2\lfloor x \rfloor$
with the real inequality $jk(j+k) \le 2x$. -/
theorem summatory_varrho_eq_card_lattice_real {x : ℝ} (hx : 0 ≤ x) :
    ArithmeticFunction.summatory varrho x =
      ((Finset.Icc 1 (2 * ⌊x⌋₊) ×ˢ Finset.Icc 1 (2 * ⌊x⌋₊)).filter
        (fun p ↦ (p.1 : ℝ) * (p.2 : ℝ) * ((p.1 : ℝ) + (p.2 : ℝ)) ≤ 2 * x)).card := by
  rw [summatory_varrho_eq_card_lattice]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  have hdvd : 2 ∣ p.1 * p.2 * (p.1 + p.2) := two_dvd_mul_mul_add p.1 p.2
  set q := p.1 * p.2 * (p.1 + p.2) / 2
  have hmul : p.1 * p.2 * (p.1 + p.2) = 2 * q := (Nat.mul_div_cancel' hdvd).symm
  have hmul_real : (p.1 : ℝ) * (p.2 : ℝ) * ((p.1 : ℝ) + (p.2 : ℝ)) = 2 * (q : ℝ) := by
    exact_mod_cast hmul
  rw [hmul, hmul_real]
  constructor
  · intro h
    have hq : q ≤ ⌊x⌋₊ := by omega
    have hqr : (q : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hq
    linarith
  · intro h
    have hqr : (q : ℝ) ≤ x := by linarith
    have hq : q ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr hqr
    omega

/-- The positive root $m = (-t^2 + \sqrt{t^4 + 8tx}) / (2t)$ of the boundary equation
$mt(m + t) = 2x$ for $t > 0$ and $x \ge 0$. -/
noncomputable def hyperbolaBound (x t : ℝ) : ℝ :=
  (-t ^ 2 + Real.sqrt (t ^ 4 + 8 * t * x)) / (2 * t)

/-- Function-level unfolding of `hyperbolaBound`. -/
theorem hyperbolaBound_def :
    hyperbolaBound = fun x t ↦ (-t ^ 2 + Real.sqrt (t ^ 4 + 8 * t * x)) / (2 * t) := by
  rfl

/-- Pointwise evaluation of `hyperbolaBound`. -/
@[simp]
theorem hyperbolaBound_apply (x t : ℝ) :
    hyperbolaBound x t = (-t ^ 2 + Real.sqrt (t ^ 4 + 8 * t * x)) / (2 * t) := by
  rfl

private lemma hyperbolaBound_nonneg {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    0 ≤ hyperbolaBound x t := by
  rw [hyperbolaBound_apply]
  apply div_nonneg _ (by positivity)
  have hsq : t ^ 2 ≤ Real.sqrt (t ^ 4 + 8 * t * x) := by
    apply Real.le_sqrt_of_sq_le
    have h8 : 0 ≤ 8 * t * x := by positivity
    linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring]
  linarith

private lemma mul_mul_add_le_iff_le_hyperbolaBound {x m t : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m)
    (ht : 0 < t) :
    m * t * (m + t) ≤ 2 * x ↔ m ≤ hyperbolaBound x t := by
  rw [hyperbolaBound_apply, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t)]
  have hpos_lhs : 0 ≤ 2 * t * m + t ^ 2 := by positivity
  have hpos_rad : 0 ≤ t ^ 4 + 8 * t * x := by positivity
  have hsq_id : (2 * t * m + t ^ 2) ^ 2 = 4 * t * (m * t * (m + t)) + t ^ 4 := by ring
  constructor
  · intro h
    have hsq : (2 * t * m + t ^ 2) ^ 2 ≤ t ^ 4 + 8 * t * x := by
      rw [hsq_id]
      have hmul : 4 * t * (m * t * (m + t)) ≤ 4 * t * (2 * x) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      linarith
    have hsqrt := Real.le_sqrt_of_sq_le hsq
    linarith
  · intro h
    have hlin : 2 * t * m + t ^ 2 ≤ Real.sqrt (t ^ 4 + 8 * t * x) := by linarith
    have hsq : (2 * t * m + t ^ 2) ^ 2 ≤ t ^ 4 + 8 * t * x := by
      calc (2 * t * m + t ^ 2) ^ 2 ≤ (Real.sqrt (t ^ 4 + 8 * t * x)) ^ 2 :=
            pow_le_pow_left₀ hpos_lhs hlin 2
        _ = t ^ 4 + 8 * t * x := Real.sq_sqrt hpos_rad
    rw [hsq_id] at hsq
    have h4 : 4 * t * (m * t * (m + t)) ≤ 4 * t * (2 * x) := by linarith
    exact le_of_mul_le_mul_left h4 (by positivity)

private lemma two_mul_hyperbolaBound {x t : ℝ} (ht : 0 < t) :
    2 * hyperbolaBound x t = -t + Real.sqrt (t ^ 2 + 8 * x / t) := by
  rw [hyperbolaBound_apply]
  have ht_ne : t ≠ 0 := ht.ne'
  have hrad : t ^ 4 + 8 * t * x = t ^ 2 * (t ^ 2 + 8 * x / t) := by
    field_simp
  have hsqrt : Real.sqrt (t ^ 4 + 8 * t * x) = t * Real.sqrt (t ^ 2 + 8 * x / t) := by
    rw [hrad, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  rw [hsqrt]
  field_simp

/-- Symmetric hyperbola decomposition for the summatory function of $\varrho$: for all real
$x \ge 0$,
$\sum_{1 \le n \le x} \varrho(n) =
  2 \sum_{1 \le n \le \lfloor x^{1/3} \rfloor} \lfloor \mathrm{hyperbolaBound}(x, n) \rfloor
  - \lfloor x^{1/3} \rfloor^2$. -/
theorem summatory_varrho_eq_hyperbola {x : ℝ} (hx : 0 ≤ x) :
    ArithmeticFunction.summatory varrho x =
      2 * (∑ n ∈ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 3)⌋₊, ⌊hyperbolaBound x n⌋₊) -
        ⌊x ^ ((1 : ℝ) / 3)⌋₊ ^ 2 := by
  rcases lt_or_ge x 1 with hlt | hx1
  · have hrpow_nonneg : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hx _
    have hrpow_lt : x ^ ((1 : ℝ) / 3) < 1 := Real.rpow_lt_one hx hlt (by norm_num)
    have hfloor : ⌊x ^ ((1 : ℝ) / 3)⌋₊ = 0 := Nat.floor_eq_zero.mpr hrpow_lt
    rw [ArithmeticFunction.summatory_eq_zero_of_lt_one _ hlt, hfloor]
    simp
  set u := x ^ ((1 : ℝ) / 3)
  set N := ⌊u⌋₊
  have hu1 : 1 ≤ u := Real.one_le_rpow hx1 (by norm_num)
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hu1
  have hu_cube : u ^ 3 = x := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hN_le_u : (N : ℝ) ≤ u := Nat.floor_le (zero_le_one.trans hu1)
  have hu_lt_succ : u < (N : ℝ) + 1 := Nat.lt_floor_add_one u
  have hN_le_floor_x : N ≤ ⌊x⌋₊ := by
    refine (Nat.le_floor_iff hx).mpr ?_
    calc (N : ℝ) ≤ u := hN_le_u
      _ = u * 1 * 1 := by ring
      _ ≤ u * u * u := by gcongr
      _ = u ^ 3 := by ring
      _ = x := hu_cube
  set M := 2 * ⌊x⌋₊
  set S := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
  set F := S.filter (fun p ↦ (p.1 : ℝ) * (p.2 : ℝ) * ((p.1 : ℝ) + (p.2 : ℝ)) ≤ 2 * x)
  set A := F.filter (fun p ↦ p.1 ≤ N)
  set B := F.filter (fun p ↦ p.2 ≤ N)
  have hF_union : F = A ∪ B := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, A, B]
    constructor
    · intro hp
      by_cases h1 : p.1 ≤ N
      · exact Or.inl ⟨hp, h1⟩
      · refine Or.inr ⟨hp, ?_⟩
        by_contra h2
        have hp1_gt : u < (p.1 : ℝ) := by
          have : (N : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast (show N + 1 ≤ p.1 by omega)
          linarith
        have hp2_gt : u < (p.2 : ℝ) := by
          have : (N : ℝ) + 1 ≤ (p.2 : ℝ) := by exact_mod_cast (show N + 1 ≤ p.2 by omega)
          linarith
        have hposu : 0 ≤ u := zero_le_one.trans hu1
        have hprod_lt : u * u < (p.1 : ℝ) * (p.2 : ℝ) :=
          mul_lt_mul'' hp1_gt hp2_gt hposu hposu
        have hsum_lt : u + u < (p.1 : ℝ) + (p.2 : ℝ) := add_lt_add hp1_gt hp2_gt
        have hlt_prod : 2 * x < (p.1 : ℝ) * (p.2 : ℝ) * ((p.1 : ℝ) + (p.2 : ℝ)) := by
          have h2x : 2 * x = (u * u) * (u + u) := by rw [← hu_cube]; ring
          rw [h2x]
          exact mul_lt_mul'' hprod_lt hsum_lt (mul_nonneg hposu hposu) (add_nonneg hposu hposu)
        have hp_le : (p.1 : ℝ) * (p.2 : ℝ) * ((p.1 : ℝ) + (p.2 : ℝ)) ≤ 2 * x :=
          (Finset.mem_filter.mp hp).2
        linarith
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hAB_card : A.card = B.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, A, B, F, S] at hp ⊢
      refine ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, ?_⟩, hp.2⟩
      linarith [hp.1.2]
    · intro p _ q _ hpq
      ext <;> simp_all
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, A, B, F, S] at hp ⊢
      refine ⟨(p.2, p.1), ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, ?_⟩, hp.2⟩, rfl⟩
      linarith [hp.1.2]
  have hAB_inter : A ∩ B = Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, A, B, F,
      S]
    constructor
    · intro h
      exact ⟨⟨h.1.1.1.1.1, h.1.2⟩, ⟨h.1.1.1.2.1, h.2.2⟩⟩
    · intro h
      have hle_m : p.1 ≤ M := by omega
      have hle_n : p.2 ≤ M := by omega
      have hprod_le : (p.1 : ℝ) * (p.2 : ℝ) * ((p.1 : ℝ) + (p.2 : ℝ)) ≤ 2 * x := by
        have hp1r : (p.1 : ℝ) ≤ u := le_trans (by exact_mod_cast h.1.2) hN_le_u
        have hp2r : (p.2 : ℝ) ≤ u := le_trans (by exact_mod_cast h.2.2) hN_le_u
        have hp10 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
        have hp20 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
        have h2x : 2 * x = u * u * (u + u) := by rw [← hu_cube]; ring
        rw [h2x]
        gcongr
      exact ⟨⟨⟨⟨⟨h.1.1, hle_m⟩, ⟨h.2.1, hle_n⟩⟩, hprod_le⟩, h.1.2⟩,
        ⟨⟨⟨⟨h.1.1, hle_m⟩, ⟨h.2.1, hle_n⟩⟩, hprod_le⟩, h.2.2⟩⟩
  have hB_card : B.card = ∑ n ∈ Finset.Icc 1 N, ⌊hyperbolaBound x n⌋₊ := by
    have hbij : B.card =
        ((Finset.Icc 1 N).sigma (fun n ↦ Finset.Icc 1 ⌊hyperbolaBound x n⌋₊)).card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, B, F, S] at hp
        simp only [Finset.mem_sigma, Finset.mem_Icc]
        have hn_pos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr hp.1.1.2.1
        have hbd : (p.1 : ℝ) ≤ hyperbolaBound x p.2 :=
          (mul_mul_add_le_iff_le_hyperbolaBound hx (Nat.cast_nonneg _) hn_pos).mp hp.1.2
        exact ⟨⟨hp.1.1.2.1, hp.2⟩, hp.1.1.1.1, (Nat.le_floor_iff
          (hyperbolaBound_nonneg hx hn_pos)).mpr hbd⟩
      · intro p _ q _ hpq
        cases p; cases q
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hpq
        ext <;> simp [hpq.1, hpq.2]
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
        have hq1_pos : (0 : ℝ) < (q.1 : ℝ) := Nat.cast_pos.mpr hq.1.1
        have hbd : (q.2 : ℝ) ≤ hyperbolaBound x q.1 :=
          (Nat.le_floor_iff (hyperbolaBound_nonneg hx hq1_pos)).mp hq.2.2
        have hprod_le : (q.2 : ℝ) * (q.1 : ℝ) * ((q.2 : ℝ) + (q.1 : ℝ)) ≤ 2 * x :=
          (mul_mul_add_le_iff_le_hyperbolaBound hx (Nat.cast_nonneg _) hq1_pos).mpr hbd
        have hq2_le_M : q.2 ≤ M := by
          have hq2_le_x : (q.2 : ℝ) ≤ x := by
            have h1 : (1 : ℝ) ≤ (q.1 : ℝ) := Nat.one_le_cast.mpr hq.1.1
            have h2 : (1 : ℝ) ≤ (q.2 : ℝ) := Nat.one_le_cast.mpr hq.2.1
            have h2q2 : 2 * (q.2 : ℝ) ≤ (q.2 : ℝ) * (q.1 : ℝ) * ((q.2 : ℝ) + (q.1 : ℝ)) := by
              calc 2 * (q.2 : ℝ) = (q.2 : ℝ) * 1 * (1 + 1) := by ring
                _ ≤ (q.2 : ℝ) * (q.1 : ℝ) * ((q.2 : ℝ) + (q.1 : ℝ)) := by gcongr
            linarith
          have : q.2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr hq2_le_x
          omega
        refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, B, F, S]
        exact ⟨⟨⟨⟨hq.2.1, hq2_le_M⟩, ⟨hq.1.1, by omega⟩⟩, hprod_le⟩, hq.1.2⟩
    rw [hbij, Finset.card_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ by simp [Nat.card_Icc]
  have hinc_exc := Finset.card_union_add_card_inter A B
  rw [← hF_union, hAB_inter, Finset.card_product, Nat.card_Icc] at hinc_exc
  have hsum_eq : ArithmeticFunction.summatory varrho x + N ^ 2 = 2 * B.card := by
    rw [summatory_varrho_eq_card_lattice_real hx]
    change F.card + N ^ 2 = 2 * B.card
    have hNsq : (N + 1 - 1) * (N + 1 - 1) = N ^ 2 := by rw [Nat.add_sub_cancel, sq]
    rw [hNsq, ← hAB_card] at hinc_exc
    omega
  rw [← hB_card]
  exact Nat.eq_sub_of_add_eq hsum_eq

private lemma sum_Icc_cast_eq (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    push_cast
    ring

/-- Explicit quantitative error bound for the simplified hyperbola expansion of $\varrho$: for
every real $x \ge 1$,
$\Bigl|\sum_{1 \le n \le x} \varrho(n) - \Bigl(-\frac{3}{2} x^{2/3} +
  \sum_{1 \le n \le x^{1/3}} \sqrt{n^2 + \frac{8x}{n}}\Bigr)\Bigr| \le 5 x^{1/3}$. -/
theorem abs_summatory_varrho_sub_hyperbola_sum_le {x : ℝ} (hx : 1 ≤ x) :
    |(ArithmeticFunction.summatory varrho x : ℝ) -
        (-(3 / 2) * x ^ ((2 : ℝ) / 3) +
          ∑ n ∈ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 3)⌋₊, Real.sqrt ((n : ℝ) ^ 2 + 8 * x / n))| ≤
      5 * x ^ ((1 : ℝ) / 3) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  set u := x ^ ((1 : ℝ) / 3)
  set N := ⌊u⌋₊
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by norm_num)
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hu1
  have hN_le_u : (N : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hu_lt_succ : u < (N : ℝ) + 1 := Nat.lt_floor_add_one u
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hu_sq : u ^ 2 = x ^ ((2 : ℝ) / 3) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have hu_cube : u ^ 3 = x := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have hN_le_hyp : ∀ n ∈ Finset.Icc 1 N, N ≤ ⌊hyperbolaBound x n⌋₊ := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    refine (Nat.le_floor_iff (hyperbolaBound_nonneg hx0 hn_pos)).mpr ?_
    refine (mul_mul_add_le_iff_le_hyperbolaBound hx0 hN_nonneg hn_pos).mp ?_
    have hnr : (n : ℝ) ≤ u := le_trans (by exact_mod_cast hn_le) hN_le_u
    have h2x : 2 * x = u * u * (u + u) := by rw [← hu_cube]; ring
    rw [h2x]
    gcongr
  have hcast_hyp : (ArithmeticFunction.summatory varrho x : ℝ) =
      2 * (∑ n ∈ Finset.Icc 1 N, (⌊hyperbolaBound x n⌋₊ : ℝ)) - (N : ℝ) ^ 2 := by
    have hsum_ge : N ^ 2 ≤ 2 * ∑ n ∈ Finset.Icc 1 N, ⌊hyperbolaBound x n⌋₊ := by
      calc N ^ 2 = N * N := sq N
        _ = ∑ _n ∈ Finset.Icc 1 N, N := by simp [Nat.card_Icc]
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ⌊hyperbolaBound x n⌋₊ :=
            Finset.sum_le_sum fun n hn ↦ hN_le_hyp n hn
        _ ≤ 2 * ∑ n ∈ Finset.Icc 1 N, ⌊hyperbolaBound x n⌋₊ := by omega
    rw [ArithmeticFunction.summatory_natCoe varrho x, summatory_varrho_eq_hyperbola hx0,
      Nat.cast_sub hsum_ge]
    push_cast
    rfl
  set R := ∑ n ∈ Finset.Icc 1 N, (hyperbolaBound x n - (⌊hyperbolaBound x n⌋₊ : ℝ))
  have hR_nonneg : 0 ≤ R := by
    refine Finset.sum_nonneg fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    exact sub_nonneg.mpr (Nat.floor_le (hyperbolaBound_nonneg hx0 hn_pos))
  have hR_le : R ≤ (N : ℝ) := by
    calc R ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          linarith [Nat.lt_floor_add_one (hyperbolaBound x n)]
      _ = (N : ℝ) := by simp [Nat.card_Icc]
  have h2sum_hyp :
      2 * (∑ n ∈ Finset.Icc 1 N, hyperbolaBound x n) =
        -(N : ℝ) * ((N : ℝ) + 1) / 2 +
          ∑ n ∈ Finset.Icc 1 N, Real.sqrt ((n : ℝ) ^ 2 + 8 * x / n) := by
    rw [Finset.mul_sum]
    have hcongr : (∑ n ∈ Finset.Icc 1 N, 2 * hyperbolaBound x n) =
        ∑ n ∈ Finset.Icc 1 N, (-(n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + 8 * x / n)) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      exact two_mul_hyperbolaBound hn_pos
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_Icc_cast_eq]
    ring
  have hfloor_eq :
      (∑ n ∈ Finset.Icc 1 N, (⌊hyperbolaBound x n⌋₊ : ℝ)) =
        (∑ n ∈ Finset.Icc 1 N, hyperbolaBound x n) - R := by
    dsimp [R]
    rw [Finset.sum_sub_distrib]
    ring
  have hdiff_eq :
      (ArithmeticFunction.summatory varrho x : ℝ) -
          (-(3 / 2) * x ^ ((2 : ℝ) / 3) +
            ∑ n ∈ Finset.Icc 1 N, Real.sqrt ((n : ℝ) ^ 2 + 8 * x / n)) =
        (3 / 2) * (u ^ 2 - (N : ℝ) ^ 2) - (1 / 2) * (N : ℝ) - 2 * R := by
    rw [hcast_hyp, hfloor_eq, mul_sub, h2sum_hyp, ← hu_sq]
    ring
  rw [hdiff_eq, abs_le]
  have hsq_diff_nonneg : 0 ≤ u ^ 2 - (N : ℝ) ^ 2 := by nlinarith
  have hsq_diff_le : u ^ 2 - (N : ℝ) ^ 2 ≤ 2 * u := by
    have h1 : u - (N : ℝ) ≤ 1 := by linarith
    have h2 : u + (N : ℝ) ≤ 2 * u := by linarith
    calc u ^ 2 - (N : ℝ) ^ 2 = (u - (N : ℝ)) * (u + (N : ℝ)) := by ring
      _ ≤ 1 * (2 * u) := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 2 * u := one_mul _
  constructor <;> linarith

/-- Simplified hyperbola asymptotic for $\varrho$:
$\sum_{1 \le n \le x} \varrho(n) = -\frac{3}{2} x^{2/3} +
  \sum_{1 \le n \le x^{1/3}} \sqrt{n^2 + \frac{8x}{n}} + O(x^{1/3})$
along `Filter.atTop`. -/
theorem summatory_varrho_hyperbola_asymptotic :
    (fun x : ℝ ↦
        (ArithmeticFunction.summatory varrho x : ℝ) -
          (-(3 / 2) * x ^ ((2 : ℝ) / 3) +
            ∑ n ∈ Finset.Icc 1 ⌊x ^ ((1 : ℝ) / 3)⌋₊, Real.sqrt ((n : ℝ) ^ 2 + 8 * x / n)))
      =O[atTop] fun x : ℝ ↦ x ^ ((1 : ℝ) / 3) := by
  refine Asymptotics.isBigO_iff.mpr ⟨5, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact abs_summatory_varrho_sub_hyperbola_sum_le hx

end Papers.arxiv_2308_02319
