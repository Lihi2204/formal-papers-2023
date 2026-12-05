module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09599.AveragedPoly
public import Papers.arxiv_2307_09599.Example
public import Papers.arxiv_2307_09599.OrbitIsolation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Main Theorems: Limit Cycles in Discontinuous Generalized Liénard Equations

Main results of de Abreu and Martins (`arXiv:2307.09599`) for the discontinuous generalized
Liénard differential system
$$\dot{x} = y, \qquad \dot{y} = -x - \varepsilon(f(x) y + \mathrm{sgn}(y) g(x)),$$
where $f, g \in \mathbb{R}[X]$ have degrees $n \ge 1$ and $m \ge 1$.

## Main declarations

* `Papers.«arxiv-2307.09599».first_order_averaging_upper_bound`:
  Remark 1 (`main.tex:110-112`), bounding the number of positive roots (with multiplicity) of the
  first-order averaged polynomial by $\lfloor n/2 \rfloor + \lfloor m/2 \rfloor + 1$.
* `Papers.«arxiv-2307.09599».main_result_sharp_limit_cycles`:
  Theorem 2 (Main Result, `\label{main-syst}`, `main.tex:103-109`), proving that for every
  $n \ge 1$ and $m \ge 1$, there exist polynomials $f, g$ of degrees $n, m$ and
  $\lfloor n/2 \rfloor + \lfloor m/2 \rfloor + 1$ pairwise disjoint families of limit cycles
  bifurcating from periodic orbits of the linear center $\dot{x} = y, \dot{y} = -x$.
* `Papers.«arxiv-2307.09599».regularizedSign_tendsto_sign_of_ne_zero`,
  `Papers.«arxiv-2307.09599».regularizedSign_zero_eq_sign`,
  `Papers.«arxiv-2307.09599».regularizedLienardVectorField_tendsto_of_snd_ne_zero`,
  `Papers.«arxiv-2307.09599».regularizedLienardVectorField_snd_zero`,
  `Papers.«arxiv-2307.09599».martins_mereu_sharp_limit_cycles`:
  Theorem 1 (Martins–Mereu, `\label{martins-mereu}`, `main.tex:92-102`), proving the
  Sotomayor–Teixeira regularization limit $\varphi_w(y) \to \mathrm{sgn}(y)$ and vector-field
  convergence `\eqref{miranda-syst2}` $\to$ `\eqref{miranda-syst}` as $w \to 0^+$, together with
  the sharp limit-cycle count $\lfloor n/2 \rfloor + 1$ for linear $g(x) = k_1 x + k_2$
  ($\deg g \le 1$) in `\eqref{miranda-syst}` (see `Papers.«arxiv-2307.09599».MartinsMereu` and
  `RegularizedLimitCycleLift` for the full small-$w$ regularized Theorem 1 on
  `\eqref{miranda-syst2}`).
* `Papers.«arxiv-2307.09599».section4_example_four_limit_cycles`:
  Section 4 (`\eqref{ex-4-cycles}`, `main.tex:338-360`), proving that the explicit degree-$(4, 2)$
  system admits four nested pairwise disjoint limit cycles bifurcating from the center circles
  of radii $1, 2, 3, 4$.
* `Papers.«arxiv-2307.09599».prop_h1_crossing_open_set`,
  `Papers.«arxiv-2307.09599».prop_h3_exists_polys_brouwer_degree`:
  Full trajectory-level Proposition 1 (`\label{proph1}`, `main.tex:262-264`) and full
  polynomial-realization Proposition 2 (`\label{proph3}`, `main.tex:279-281`).

## Source correspondence

- `main.tex` (`arXiv:2307.09599`):
  - `\eqref{miranda-syst}`, `\eqref{miranda-syst2}`, Theorem 1 `\label{martins-mereu}`
    (`main.tex:90-102`): `regularizedSign_tendsto_sign_of_ne_zero`,
    `regularizedSign_zero_eq_sign`, `regularizedLienardVectorField_tendsto_of_snd_ne_zero`,
    `regularizedLienardVectorField_snd_zero`, `martins_mereu_sharp_limit_cycles` (with the
    regularized small-$w$ upper/sharpness bounds and fixed-$w$ counterexample in `MartinsMereu`).
  - Theorem 2 `\label{main-syst}` (`main.tex:103-109`): `main_result_sharp_limit_cycles`.
  - Remark 1 (`main.tex:110-112`): `first_order_averaging_upper_bound`.
  - Theorem 3 `\label{aver-theo-2}` (`main.tex:140-178`): two-zone specialization in
    `DiscontinuousAveraging`; full finite-dimensional statement (`TauCeti.brouwerDegree`) in
    `GeneralDiscontinuousAveraging`.
  - Proposition 1 `\label{proph1}` (`main.tex:262-278`): `prop_h1_crossing_open_set`.
  - Proposition 2 `\label{proph3}` (`main.tex:279-302`): `prop_h3_exists_polys_brouwer_degree`.
  - Section 4 (`main.tex:304-360`, `\eqref{ex-4-cycles}`):
    `section4_example_four_limit_cycles`.

## Formalization notes

None in this module; see `README.md#formalization-notes` for compiled source discrepancies in
`main.tex:99-101` (`erratum_martins_mereu_fixed_w_counterexample` in `MartinsMereu`),
`main.tex:246`, `main.tex:254-257, 291`, `main.tex:274-275`, and `main.tex:323`.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2307_09599

/-! ### 1. Remark 1: First-Order Averaging Root Bound -/

/-- **Remark 1 (`main.tex:110-112`)**: For any real polynomials $f, g \in \mathbb{R}[X]$, the
first-order averaged polynomial `averagedPoly f g` has at most
$\lfloor \deg f / 2 \rfloor + \lfloor \deg g / 2 \rfloor + 1$ positive real roots counted with
multiplicity, bounding the maximum number of limit cycles detectable via first-order averaging. -/
theorem first_order_averaging_upper_bound (f g : ℝ[X]) :
    (averagedPoly f g).roots.countP (0 < ·) ≤ f.natDegree / 2 + g.natDegree / 2 + 1 :=
  card_pos_roots_averagedPoly_le f g

/-! ### 2. Theorem 2 (`\label{main-syst}`): Main Result -/

/-- **Theorem 2 (Main Result, `\label{main-syst}`, `main.tex:103-109`)**:
For every $n \ge 1$ and $m \ge 1$, there exist real polynomials $f, g \in \mathbb{R}[X]$ of
degrees $\deg f = n$ and $\deg g = m$ such that the discontinuous generalized Liénard system
$$\dot{x} = y, \qquad \dot{y} = -x - \varepsilon(f(x) y + \mathrm{sgn}(y) g(x))$$
admits $N = \lfloor n/2 \rfloor + \lfloor m/2 \rfloor + 1$ distinct positive radii
$0 < r_0 < \dots < r_{N-1}$ and limit-cycle families $\Gamma_i(\varepsilon)$ bifurcating from
the circles $\{x^2 + y^2 = r_i^2\}$ of the unperturbed linear center as $\varepsilon \to 0$,
which for all sufficiently small $|\varepsilon| \neq 0$ are pairwise disjoint limit cycles. -/
theorem main_result_sharp_limit_cycles {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ (f g : ℝ[X]),
      f.natDegree = n ∧
      g.natDegree = m ∧
      ∃ (N : ℕ) (r : Fin N → ℝ) (Γ : Fin N → ℝ → Set (ℝ × ℝ)),
        N = n / 2 + m / 2 + 1 ∧
        StrictMono r ∧
        (∀ i : Fin N, 0 < r i) ∧
        (∀ i : Fin N, BifurcatesFromCenterCircle f g (r i) (Γ i)) ∧
        ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
          (∀ i : Fin N, IsLimitCycle f g ε (Γ i ε)) ∧
          (∀ i j : Fin N, i ≠ j → Disjoint (Γ i ε) (Γ j ε)) := by
  obtain ⟨f, g, hf_deg, hg_deg, N, r, hN, hr_mono, hr_pos, hfa, hd, hf', _⟩ :=
    exists_polys_exact_simple_pos_roots_averagedFunc hn hm
  obtain ⟨Γ, hΓ_bif, ε₁, hε₁, hΓ_disj⟩ :=
    bifurcatesFromCenterCircle_of_forall_simple_roots hr_mono.injective hr_pos hfa hd hf'
  by_cases hN0 : N = 0
  · subst hN0
    exact ⟨f, g, hf_deg, hg_deg, 0, r, Γ, hN, hr_mono, hr_pos, hΓ_bif, 1, zero_lt_one,
      fun _ _ _ ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩
  have hex_ε : ∀ i : Fin N, ∃ εi > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < εi →
      IsLimitCycle f g ε (Γ i ε) ∧
        ∀ p ∈ Γ i ε, |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - r i| < 1 :=
    fun i ↦ hΓ_bif i 1 zero_lt_one
  choose εi hεi_pos hεi_spec using hex_ε
  let ε_lc := Finset.univ.inf' huniv εi
  have hε_lc : 0 < ε_lc := (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hεi_pos i
  refine ⟨f, g, hf_deg, hg_deg, N, r, Γ, hN, hr_mono, hr_pos, hΓ_bif,
    min ε₁ ε_lc, lt_min hε₁ hε_lc, fun ε hε_ne hε ↦ ⟨fun i ↦ ?_, hΓ_disj ε hε_ne
      (lt_of_lt_of_le hε (min_le_left _ _))⟩⟩
  exact (hεi_spec i ε hε_ne ((lt_of_lt_of_le hε (min_le_right _ _)).trans_le
    (Finset.inf'_le εi (Finset.mem_univ i)))).1

/-! ### 3. Theorem 1 (`\label{martins-mereu}`): Martins–Mereu Regularization and $m = 1$ Case -/

/-- Exact stabilization of the Sotomayor–Teixeira piecewise-linear regularization
$\varphi_w(y) = \mathrm{regularizedSign}\ w\ y$ for $0 < w < |y|$ (`main.tex:90-98`). -/
theorem regularizedSign_eq_sign_of_lt_abs {w y : ℝ} (hw : 0 < w) (hwy : w < |y|) :
    regularizedSign w y = Real.sign y := by
  rw [regularizedSign_apply]
  rcases lt_or_gt_of_ne (abs_pos.mp (hw.trans hwy)) with hy | hy
  · rw [abs_of_neg hy] at hwy
    rw [Real.sign_of_neg hy]
    split_ifs <;> linarith
  · rw [abs_of_pos hy] at hwy
    rw [Real.sign_of_pos hy]
    split_ifs <;> linarith

/-- **Sotomayor–Teixeira regularization limit (`main.tex:98`)**: For every $y \neq 0$,
$\varphi_w(y) \to \mathrm{sgn}(y)$ as $w \to 0^+$. -/
theorem regularizedSign_tendsto_sign_of_ne_zero {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun w : ℝ ↦ regularizedSign w y) (𝓝[>] 0) (𝓝 (Real.sign y)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hy)] with w hw
  exact (regularizedSign_eq_sign_of_lt_abs hw.1 hw.2).symm

/-- At $y = 0$, the Sotomayor–Teixeira regularization $\varphi_w(0) = 0 = \mathrm{sgn}(0)$ for
every $w > 0$. -/
theorem regularizedSign_zero_eq_sign {w : ℝ} (hw : 0 < w) :
    regularizedSign w 0 = Real.sign 0 := by
  simp [regularizedSign_apply, hw.le]

/-- **Vector-field convergence (`\eqref{miranda-syst2}` $\to$ `\eqref{miranda-syst}`)**:
At every point $p = (x, y)$ away from $\{y = 0\}$, `regularizedLienardVectorField f g w ε p`
converges to `lienardVectorField f g ε p` as $w \to 0^+$ (indeed equals it for $0 < w < |y|$). -/
theorem regularizedLienardVectorField_tendsto_of_snd_ne_zero
    (f g : ℝ[X]) (ε : ℝ) {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    Tendsto (fun w : ℝ ↦ regularizedLienardVectorField f g w ε p)
      (𝓝[>] 0) (𝓝 (lienardVectorField f g ε p)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hp)] with w hw
  rw [regularizedLienardVectorField_apply, lienardVectorField_apply,
    regularizedSign_eq_sign_of_lt_abs hw.1 hw.2]

/-- Along $\{y = 0\}$, the regularized vector field matches `lienardVectorField` for every $w > 0$.
-/
theorem regularizedLienardVectorField_snd_zero (f g : ℝ[X]) {w : ℝ} (hw : 0 < w) (ε x : ℝ) :
    regularizedLienardVectorField f g w ε (x, 0) = lienardVectorField f g ε (x, 0) := by
  rw [regularizedLienardVectorField_apply, lienardVectorField_apply,
    regularizedSign_zero_eq_sign hw]

/-- **Theorem 1 (Martins–Mereu discontinuous $m = 1$ corollary, `\label{martins-mereu}`,
`main.tex:92-102`)**: When $g(x) = k_1 x + k_2$ has degree $\le 1$ ($k_1, k_2 \in \mathbb{R}$) and
$f(x)$ has degree $n \ge 1$, the first-order averaged polynomial has at most
$\lfloor n/2 \rfloor + 1$ positive roots, and there exist $f$ of degree $n$ and linear
$g(x) = k_1 x + k_2$ ($\deg g = 1$, $k_1 \neq 0$) for which the discontinuous Liénard system
`\eqref{miranda-syst}` admits $\lfloor n/2 \rfloor + 1$ pairwise disjoint limit cycles bifurcating
from the linear center. -/
theorem martins_mereu_sharp_limit_cycles {n : ℕ} (hn : 1 ≤ n) :
    (∀ (f g : ℝ[X]), g.natDegree ≤ 1 →
      (averagedPoly f g).roots.countP (0 < ·) ≤ f.natDegree / 2 + 1) ∧
    ∃ (f : ℝ[X]) (k₁ k₂ : ℝ),
      f.natDegree = n ∧
      k₁ ≠ 0 ∧
      let g : ℝ[X] := Polynomial.C k₁ * Polynomial.X + Polynomial.C k₂
      g.natDegree = 1 ∧
      ∃ (N : ℕ) (r : Fin N → ℝ) (Γ : Fin N → ℝ → Set (ℝ × ℝ)),
        N = n / 2 + 1 ∧
        StrictMono r ∧
        (∀ i : Fin N, 0 < r i) ∧
        (∀ i : Fin N, BifurcatesFromCenterCircle f g (r i) (Γ i)) ∧
        ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
          (∀ i : Fin N, IsLimitCycle f g ε (Γ i ε)) ∧
          (∀ i j : Fin N, i ≠ j → Disjoint (Γ i ε) (Γ j ε)) := by
  refine ⟨fun f g hg1 ↦ ?_, ?_⟩
  · have h := first_order_averaging_upper_bound f g
    have hg_div : g.natDegree / 2 = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · obtain ⟨f, g, hf_deg, hg_deg, N, r, Γ, hN, hr_mono, hr_pos, hΓ_bif, ε₀, hε₀, hΓ_eps⟩ :=
      main_result_sharp_limit_cycles hn le_rfl
    have hg_eq : g = Polynomial.C (g.coeff 1) * Polynomial.X + Polynomial.C (g.coeff 0) := by
      ext d
      rcases eq_or_ne d 0 with rfl | hd0
      · simp
      · rcases eq_or_ne d 1 with rfl | hd1
        · simp
        · have hgt : g.natDegree < d := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_of_ne_one hd1, mul_zero, zero_add,
            Polynomial.coeff_C_of_ne_zero hd0]
    have hk₁_ne : g.coeff 1 ≠ 0 := by
      intro h0
      rw [hg_eq, h0, map_zero, zero_mul, zero_add, Polynomial.natDegree_C] at hg_deg
      omega
    refine ⟨f, g.coeff 1, g.coeff 0, hf_deg, hk₁_ne, ?_⟩
    dsimp only
    rw [← hg_eq]
    refine ⟨hg_deg, N, r, Γ, ?_, hr_mono, hr_pos, hΓ_bif, ε₀, hε₀, hΓ_eps⟩
    omega

/-! ### 4. Section 4 (`\eqref{ex-4-cycles}`): Explicit System with Four Limit Cycles -/

/-- **Section 4 (`\eqref{ex-4-cycles}`, `main.tex:338-360`)**:
For the explicit polynomials
$$f(x) = \frac{8 x^4}{225\pi} - \frac{52 x^2}{45\pi} - \frac{476}{225\pi} \quad (\deg f = 4), \qquad
  g(x) = x^2 + \frac{4}{15} \quad (\deg g = 2),$$
the sharp lower bound is $\lfloor 4/2 \rfloor + \lfloor 2/2 \rfloor + 1 = 4$, and there exist four
families of limit cycles $\Gamma_0, \Gamma_1, \Gamma_2, \Gamma_3$ bifurcating from the center
circles of radii $1, 2, 3, 4$, which for all sufficiently small $|\varepsilon| \neq 0$ are
pairwise disjoint limit cycles of `\eqref{ex-4-cycles}`. -/
theorem section4_example_four_limit_cycles :
    exampleFourCyclesF.natDegree / 2 + exampleFourCyclesG.natDegree / 2 + 1 = 4 ∧
    let r : Fin 4 → ℝ := ![1, 2, 3, 4]
    ∃ Γ : Fin 4 → ℝ → Set (ℝ × ℝ),
      (∀ i : Fin 4, BifurcatesFromCenterCircle exampleFourCyclesF exampleFourCyclesG (r i) (Γ i)) ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        (∀ i : Fin 4, IsLimitCycle exampleFourCyclesF exampleFourCyclesG ε (Γ i ε)) ∧
        (∀ i j : Fin 4, i ≠ j → Disjoint (Γ i ε) (Γ j ε)) := by
  refine ⟨by rw [exampleFourCyclesF_natDegree, exampleFourCyclesG_natDegree], ?_⟩
  dsimp only
  let r : Fin 4 → ℝ := ![1, 2, 3, 4]
  let f' : Fin 4 → ℝ := ![-11 / (75 * Real.pi), 4 / (75 * Real.pi),
    -13 / (225 * Real.pi), 14 / (75 * Real.pi)]
  have hr_inj : Function.Injective r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [r]
  have hr_pos : ∀ i : Fin 4, 0 < r i := by
    intro i; fin_cases i <;> simp [r]
  have hfa : ∀ i : Fin 4, averagedFunc exampleFourCyclesF exampleFourCyclesG (r i) = 0 := by
    intro i
    rw [exampleFourCycles_pos_roots_iff (hr_pos i)]
    fin_cases i <;> simp [r]
  obtain ⟨hd1, hd2, hd3, hd4, _, _, _, _⟩ := exampleFourCycles_deriv_at_roots
  have hd : ∀ i : Fin 4,
      HasDerivAt (averagedFunc exampleFourCyclesF exampleFourCyclesG) (f' i) (r i) := by
    intro i
    fin_cases i
    · exact hd1
    · exact hd2
    · exact hd3
    · exact hd4
  have hf' : ∀ i : Fin 4, f' i ≠ 0 := by
    intro i
    have hpi := Real.pi_ne_zero
    fin_cases i <;> simp [f', hpi]
  obtain ⟨Γ, hΓ_bif, ε₁, hε₁, hΓ_disj⟩ :=
    bifurcatesFromCenterCircle_of_forall_simple_roots hr_inj hr_pos hfa hd hf'
  have hex_ε : ∀ i : Fin 4, ∃ εi > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < εi →
      IsLimitCycle exampleFourCyclesF exampleFourCyclesG ε (Γ i ε) ∧
        ∀ p ∈ Γ i ε, |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - r i| < 1 :=
    fun i ↦ hΓ_bif i 1 zero_lt_one
  choose εi hεi_pos hεi_spec using hex_ε
  have huniv : (Finset.univ : Finset (Fin 4)).Nonempty := Finset.univ_nonempty
  let ε_lc := Finset.univ.inf' huniv εi
  have hε_lc : 0 < ε_lc := (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hεi_pos i
  refine ⟨Γ, hΓ_bif, min ε₁ ε_lc, lt_min hε₁ hε_lc, fun ε hε_ne hε ↦ ⟨fun i ↦ ?_,
    hΓ_disj ε hε_ne (lt_of_lt_of_le hε (min_le_left _ _))⟩⟩
  exact (hεi_spec i ε hε_ne ((lt_of_lt_of_le hε (min_le_right _ _)).trans_le
    (Finset.inf'_le εi (Finset.mem_univ i)))).1

/-! ### 5. Propositions 1 and 2: Full Trajectory Reaching and Brouwer Degree Statements -/

private lemma lienard_snd_ne_zero_hasDerivAt {f g : ℝ[X]} {ε t : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ_sol : IsDiscontinuousLienardSol f g ε γ) (hy_ne : (γ t).2 ≠ 0) :
    HasDerivAt (fun s ↦ (γ s).1) (lienardVectorField f g ε (γ t)).1 t ∧
    HasDerivAt (fun s ↦ (γ s).2) (lienardVectorField f g ε (γ t)).2 t := by
  have hsgn_ev : (fun s ↦ Real.sign (γ s).2) =ᶠ[𝓝 t] fun _ ↦ Real.sign (γ t).2 := by
    rcases lt_or_gt_of_ne hy_ne with hneg | hpos
    · filter_upwards [(continuous_snd.comp hγ_sol.1).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hneg)] with s hs
      rw [Real.sign_of_neg (show (γ s).2 < 0 from hs), Real.sign_of_neg hneg]
    · filter_upwards [(continuous_snd.comp hγ_sol.1).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds hpos)] with s hs
      rw [Real.sign_of_pos (show 0 < (γ s).2 from hs), Real.sign_of_pos hpos]
  have hU_open : ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      ∀ s ∈ U, Real.sign (γ s).2 = Real.sign (γ t).2 := by
    rcases lt_or_gt_of_ne hy_ne with hneg | hpos
    · refine ⟨(fun s ↦ (γ s).2) ⁻¹' Set.Iio 0,
        isOpen_Iio.preimage (continuous_snd.comp hγ_sol.1), hneg, fun s hs ↦ ?_⟩
      rw [Real.sign_of_neg hs, Real.sign_of_neg hneg]
    · refine ⟨(fun s ↦ (γ s).2) ⁻¹' Set.Ioi 0,
        isOpen_Ioi.preimage (continuous_snd.comp hγ_sol.1), hpos, fun s hs ↦ ?_⟩
      rw [Real.sign_of_pos hs, Real.sign_of_pos hpos]
  obtain ⟨U, hU_open, htU, hU_sgn⟩ := hU_open
  have hint1 : ∀ a b : ℝ, IntervalIntegrable
      (fun s ↦ (lienardVectorField f g ε (γ s)).1) volume a b := fun a b ↦
    (continuous_snd.comp hγ_sol.1).intervalIntegrable a b
  have hint2 : ∀ a b : ℝ, IntervalIntegrable
      (fun s ↦ (lienardVectorField f g ε (γ s)).2) volume a b :=
    intervalIntegrable_lienardVectorField_snd hγ_sol.1
  refine ⟨?_, ?_⟩
  · have hc1 : ContinuousAt (fun s ↦ (lienardVectorField f g ε (γ s)).1) t :=
      (continuous_snd.comp hγ_sol.1).continuousAt
    have hprim := intervalIntegral.integral_hasDerivAt_right (hint1 t t)
      ((continuous_snd.comp hγ_sol.1).continuousOn.stronglyMeasurableAtFilter
        isOpen_univ t (Set.mem_univ t)) hc1
    have hcongr : (fun s ↦ ∫ w in t..s, (lienardVectorField f g ε (γ w)).1) =
        fun s ↦ (γ s).1 - (γ t).1 := funext fun s ↦ ((hγ_sol.2 t s).1).symm
    rw [hcongr] at hprim
    simpa using hprim.add_const (γ t).1
  · have hc2 : ContinuousAt (fun s ↦ (lienardVectorField f g ε (γ s)).2) t := by
      have hcc : ContinuousAt (fun s ↦ -(γ s).1 - ε * (f.eval (γ s).1 * (γ s).2 +
          Real.sign (γ t).2 * g.eval (γ s).1)) t :=
        ((continuous_fst.comp hγ_sol.1).neg.sub (continuous_const.mul
          (((f.continuous.comp (continuous_fst.comp hγ_sol.1)).mul
            (continuous_snd.comp hγ_sol.1)).add
            (continuous_const.mul
              (g.continuous.comp (continuous_fst.comp hγ_sol.1)))))).continuousAt
      refine hcc.congr ?_
      filter_upwards [hsgn_ev] with s hs
      dsimp [lienardVectorField_apply]; rw [hs]
    have h2_on : ContinuousOn (fun s ↦ (lienardVectorField f g ε (γ s)).2) U := by
      have hcc : Continuous (fun s ↦ -(γ s).1 - ε * (f.eval (γ s).1 * (γ s).2 +
          Real.sign (γ t).2 * g.eval (γ s).1)) :=
        (continuous_fst.comp hγ_sol.1).neg.sub (continuous_const.mul
          (((f.continuous.comp (continuous_fst.comp hγ_sol.1)).mul
            (continuous_snd.comp hγ_sol.1)).add
            (continuous_const.mul (g.continuous.comp (continuous_fst.comp hγ_sol.1)))))
      exact hcc.continuousOn.congr fun s hs ↦ by
        rw [lienardVectorField_apply, hU_sgn s hs]
    have hprim := intervalIntegral.integral_hasDerivAt_right (hint2 t t)
      (h2_on.stronglyMeasurableAtFilter hU_open t htU) hc2
    have hcongr : (fun s ↦ ∫ w in t..s, (lienardVectorField f g ε (γ w)).2) =
        fun s ↦ (γ s).2 - (γ t).2 := funext fun s ↦ ((hγ_sol.2 t s).2).symm
    rw [hcongr] at hprim
    simpa using hprim.add_const (γ t).2

/-- **Proposition 1 (Full trajectory-level statement, `\label{proph1}`, `main.tex:262-264`)**:
For the discontinuous generalized Liénard system `\eqref{main-syst}`, there exists an open bounded
nonempty set $C \subset \mathbb{R}^2$ such that for all sufficiently small $|\varepsilon| \neq 0$,
$\overline{C} \cap \{y = 0\} \subset \Sigma^c$, and every Carathéodory solution starting in $C$
remains inside the annulus $\{1 < x^2 + y^2 < 9\}$ over $[t_0, t_0 + 4\pi]$ and reaches
$\Sigma = \{y = 0\}$ inside $\Sigma^c$. -/
theorem prop_h1_crossing_open_set (f g : ℝ[X]) :
    ∃ C : Set (ℝ × ℝ), IsOpen C ∧ Bornology.IsBounded C ∧ C.Nonempty ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        (∀ x : ℝ, (x, 0) ∈ closure C → IsLienardCrossingPoint f g ε x) ∧
        (∀ (γ : ℝ → ℝ × ℝ) (t₀ : ℝ), IsDiscontinuousLienardSol f g ε γ → γ t₀ ∈ C →
          ∃ t₁ ∈ Set.Icc t₀ (t₀ + 4 * Real.pi),
            (γ t₁).2 = 0 ∧ IsLienardCrossingPoint f g ε (γ t₁).1) := by
  let C : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | (3 / 2 : ℝ) ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < (5 / 2 : ℝ) ^ 2}
  have hC_open : IsOpen C :=
    (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  have hC_bdd : Bornology.IsBounded C := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 5 / 2)).subset fun p hp ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hx : |p.1| ≤ 5 / 2 := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith [hp.2, sq_nonneg p.2])).trans_eq
        (Real.sqrt_sq (by norm_num))
    have hy : |p.2| ≤ 5 / 2 := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (by nlinarith [hp.2, sq_nonneg p.1])).trans_eq
        (Real.sqrt_sq (by norm_num))
    exact ⟨hx, hy⟩
  have hC_ne : C.Nonempty := ⟨(2, 0), by dsimp [C]; norm_num⟩
  obtain ⟨ε₁, hε₁, MA, hMA, _, _, hMA_bd, hcart_bd, hang_bd, _⟩ :=
    exists_annulus_bounds f g (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)
  obtain ⟨ε_cross, hε_cross, hcross⟩ :=
    prop_h1_crossing_annulus f g (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)
  obtain ⟨Mf₀, hMf₀⟩ := isCompact_Icc.exists_bound_of_continuousOn f.continuous.continuousOn
  obtain ⟨Mg₀, hMg₀⟩ := isCompact_Icc.exists_bound_of_continuousOn g.continuous.continuousOn
  let Mf := max Mf₀ 0
  let Mg := max Mg₀ 0
  have hMf : 0 ≤ Mf := le_max_right _ _
  have hMg : 0 ≤ Mg := le_max_right _ _
  have hf_bd : ∀ x : ℝ, |x| ≤ 3 → |f.eval x| ≤ Mf := fun x hx ↦ by
    have h := hMf₀ x (abs_le.mp hx); rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hg_bd : ∀ x : ℝ, |x| ≤ 3 → |g.eval x| ≤ Mg := fun x hx ↦ by
    have h := hMg₀ x (abs_le.mp hx); rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  let M_drift := 3 * (Mf * 3 + Mg)
  have hM_drift : 0 ≤ M_drift := by positivity
  let ε₀ := min (min ε₁ ε_cross) (min (1 / (2 * (MA + 1))) (1 / (8 * Real.pi * (M_drift + 1))))
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε₁ hε_cross) (lt_min (by positivity) (by positivity))
  refine ⟨C, hC_open, hC_bdd, hC_ne, ε₀, hε₀, fun ε hε_ne hε ↦ ⟨?_, ?_⟩⟩
  · intro x hx
    let Cbar : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | (3 / 2 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ (5 / 2 : ℝ) ^ 2}
    have hCbar_closed : IsClosed Cbar :=
      (isClosed_le continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
        (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
    have hsub : closure C ⊆ Cbar := closure_minimal (fun p hp ↦ ⟨hp.1.le, hp.2.le⟩) hCbar_closed
    have hmem := hsub hx
    dsimp [Cbar] at hmem
    rw [zero_pow (by norm_num : 2 ≠ 0), add_zero] at hmem
    have hax : |x| ∈ Set.Icc (1 : ℝ) 3 := by
      constructor
      · have h1 : (1 : ℝ) ≤ x ^ 2 := by linarith [hmem.1]
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_one, Real.sqrt_sq_eq_abs] at h2
      · have h1 : x ^ 2 ≤ 3 ^ 2 := by linarith [hmem.2]
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num)] at h2
    have hε_c : |ε| < ε_cross := (lt_of_lt_of_le hε (min_le_left _ _)).trans_le (min_le_right _ _)
    exact (hcross ε hε_ne hε_c).1 x hax
  · intro γ t₀ hγ_sol hγ0
    have hε₁_lt : |ε| < ε₁ := (lt_of_lt_of_le hε (min_le_left _ _)).trans_le (min_le_left _ _)
    have hε_c : |ε| < ε_cross := (lt_of_lt_of_le hε (min_le_left _ _)).trans_le (min_le_right _ _)
    have hε_ma : |ε| < 1 / (2 * (MA + 1)) :=
      (lt_of_lt_of_le hε (min_le_right _ _)).trans_le (min_le_left _ _)
    have hε_dr : |ε| < 1 / (8 * Real.pi * (M_drift + 1)) :=
      (lt_of_lt_of_le hε (min_le_right _ _)).trans_le (min_le_right _ _)
    let r_sq : ℝ → ℝ := fun t ↦ (γ t).1 ^ 2 + (γ t).2 ^ 2
    have hr_sq_cont : Continuous r_sq :=
      ((continuous_fst.comp hγ_sol.1).pow 2).add ((continuous_snd.comp hγ_sol.1).pow 2)
    have hr_sq_deriv : ∀ t : ℝ, HasDerivAt r_sq
        (-2 * ε * (γ t).2 *
          (f.eval (γ t).1 * (γ t).2 + Real.sign (γ t).2 * g.eval (γ t).1)) t := by
      intro t
      have hint1 : ∀ a b : ℝ, IntervalIntegrable
          (fun s ↦ (lienardVectorField f g ε (γ s)).1) volume a b := fun a b ↦
        (continuous_snd.comp hγ_sol.1).intervalIntegrable a b
      have hx_d : HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t := by
        have hc1 : ContinuousAt (fun s ↦ (lienardVectorField f g ε (γ s)).1) t :=
          (continuous_snd.comp hγ_sol.1).continuousAt
        have hprim := intervalIntegral.integral_hasDerivAt_right (hint1 t t)
          ((continuous_snd.comp hγ_sol.1).continuousOn.stronglyMeasurableAtFilter
            isOpen_univ t (Set.mem_univ t)) hc1
        have hcongr : (fun s ↦ ∫ w in t..s, (lienardVectorField f g ε (γ w)).1) =
            fun s ↦ (γ s).1 - (γ t).1 := funext fun s ↦ ((hγ_sol.2 t s).1).symm
        rw [hcongr] at hprim
        simpa using hprim.add_const (γ t).1
      have hx_sq : HasDerivAt (fun s ↦ (γ s).1 ^ 2) (2 * (γ t).1 * (γ t).2) t := by
        convert hx_d.pow 2 using 1; ring
      have hy_sq : HasDerivAt (fun s ↦ (γ s).2 ^ 2)
          (2 * (γ t).2 * (lienardVectorField f g ε (γ t)).2) t := by
        by_cases hy0 : (γ t).2 = 0
        · rw [hy0, mul_zero, zero_mul, hasDerivAt_iff_tendsto_slope]
          let dom : ℝ → ℝ := fun s ↦
            |(γ s).1| + |ε| * (|f.eval (γ s).1| * |(γ s).2| + |g.eval (γ s).1|)
          have hdom_cont : Continuous dom :=
            (continuous_fst.comp hγ_sol.1).norm.add (continuous_const.mul
              (((f.continuous.comp (continuous_fst.comp hγ_sol.1)).norm.mul
                (continuous_snd.comp hγ_sol.1).norm).add
                (g.continuous.comp (continuous_fst.comp hγ_sol.1)).norm))
          obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hdom_cont.continuousOn
          let M := max M₀ 0
          have hM_nn : 0 ≤ M := le_max_right _ _
          have hv2_bd : ∀ w ∈ Set.Icc (t - 1) (t + 1),
              |(lienardVectorField f g ε (γ w)).2| ≤ M := by
            intro w hw
            have h1 : |(lienardVectorField f g ε (γ w)).2| ≤ dom w := by
              rw [lienardVectorField_apply]
              have hsub : |-(γ w).1 - ε * (f.eval (γ w).1 * (γ w).2 +
                    Real.sign (γ w).2 * g.eval (γ w).1)| ≤
                  |(γ w).1| + |ε| *
                    |f.eval (γ w).1 * (γ w).2 + Real.sign (γ w).2 * g.eval (γ w).1| := by
                calc |-(γ w).1 - ε * (f.eval (γ w).1 * (γ w).2 +
                        Real.sign (γ w).2 * g.eval (γ w).1)|
                    = |-(γ w).1 + -(ε * (f.eval (γ w).1 * (γ w).2 +
                        Real.sign (γ w).2 * g.eval (γ w).1))| := by rw [sub_eq_add_neg]
                  _ ≤ |-(γ w).1| + |-(ε * (f.eval (γ w).1 * (γ w).2 +
                        Real.sign (γ w).2 * g.eval (γ w).1))| := abs_add_le _ _
                  _ = |(γ w).1| + |ε| * |f.eval (γ w).1 * (γ w).2 +
                        Real.sign (γ w).2 * g.eval (γ w).1| := by
                        rw [abs_neg, abs_neg, abs_mul]
              have hsum : |f.eval (γ w).1 * (γ w).2 + Real.sign (γ w).2 * g.eval (γ w).1| ≤
                  |f.eval (γ w).1| * |(γ w).2| + |g.eval (γ w).1| := by
                calc |f.eval (γ w).1 * (γ w).2 + Real.sign (γ w).2 * g.eval (γ w).1|
                    ≤ |f.eval (γ w).1 * (γ w).2| +
                        |Real.sign (γ w).2 * g.eval (γ w).1| := abs_add_le _ _
                  _ = |f.eval (γ w).1| * |(γ w).2| +
                        |Real.sign (γ w).2| * |g.eval (γ w).1| := by rw [abs_mul, abs_mul]
                  _ ≤ |f.eval (γ w).1| * |(γ w).2| + 1 * |g.eval (γ w).1| := by
                        gcongr; exact abs_real_sign_le_one _
                  _ = |f.eval (γ w).1| * |(γ w).2| + |g.eval (γ w).1| := by ring
              have hmul : |ε| * |f.eval (γ w).1 * (γ w).2 + Real.sign (γ w).2 * g.eval (γ w).1| ≤
                  |ε| * (|f.eval (γ w).1| * |(γ w).2| + |g.eval (γ w).1|) :=
                mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
              dsimp [dom]; linarith
            have h2 : ‖dom w‖ ≤ M₀ := hM₀ w hw
            rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [dom]; positivity)] at h2
            exact h1.trans (h2.trans (le_max_left _ _))
          have hzero : Tendsto (fun s ↦ M ^ 2 * |s - t|) (𝓝[≠] t) (𝓝 0) := by
            have hc : ContinuousAt (fun s : ℝ ↦ M ^ 2 * |s - t|) t :=
              (continuous_const.mul ((continuous_id.sub continuous_const).abs)).continuousAt
            have h0 : M ^ 2 * |t - t| = 0 := by simp
            exact (hc.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [h0])
          refine squeeze_zero_norm' ?_ hzero
          have hmem_nhds : Metric.ball t 1 ∈ 𝓝[≠] t :=
            nhdsWithin_le_nhds (Metric.ball_mem_nhds t zero_lt_one)
          filter_upwards [hmem_nhds, self_mem_nhdsWithin] with s hs hs_ne
          have hst_lt : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
          have hIcc_sub : Set.uIcc t s ⊆ Set.Icc (t - 1) (t + 1) := by
            intro w hw
            rcases Set.mem_uIcc.mp hw with ⟨htw, hws⟩ | ⟨hsw, hwt⟩
            · exact ⟨by linarith, by linarith [(abs_lt.mp hst_lt).2]⟩
            · exact ⟨by linarith [(abs_lt.mp hst_lt).1], by linarith⟩
          have hy_bd : |(γ s).2| ≤ M * |s - t| := by
            have hdiff : (γ s).2 = ∫ w in t..s, (lienardVectorField f g ε (γ w)).2 := by
              have h := (hγ_sol.2 t s).2; rwa [hy0, sub_zero] at h
            rw [hdiff, ← Real.norm_eq_abs]
            exact intervalIntegral.norm_integral_le_of_norm_le_const fun w hw ↦ by
              rw [Real.norm_eq_abs]
              exact hv2_bd w (hIcc_sub (Set.Ioc_subset_Icc_self hw))
          rw [slope_def_field, hy0, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.norm_eq_abs,
            abs_div, abs_pow]
          have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hs_ne)
          rw [div_le_iff₀ hst_pos]
          calc |(γ s).2| ^ 2 ≤ (M * |s - t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy_bd 2
            _ = M ^ 2 * |s - t| * |s - t| := by ring
        · have hy_d := (lienard_snd_ne_zero_hasDerivAt hγ_sol hy0).2
          convert hy_d.pow 2 using 1; ring
      convert hx_sq.add hy_sq using 1
      rw [lienardVectorField_apply]; ring
    have hr_ann : ∀ t ∈ Set.Icc t₀ (t₀ + 4 * Real.pi), 1 < r_sq t ∧ r_sq t < 9 := by
      by_contra hnot
      push Not at hnot
      let S := {t ∈ Set.Icc t₀ (t₀ + 4 * Real.pi) | r_sq t ≤ 1 ∨ 9 ≤ r_sq t}
      have hS_ne : S.Nonempty := by
        obtain ⟨t, ht, hbad⟩ := hnot
        exact ⟨t, ht, le_or_gt (r_sq t) 1 |>.imp id fun h1 ↦ hbad h1⟩
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter ((isClosed_le hr_sq_cont continuous_const).union
          (isClosed_le continuous_const hr_sq_cont))
      have hS_bdd : BddBelow S := ⟨t₀, fun t ht ↦ ht.1.1⟩
      let t_exit := sInf S
      have ht_mem : t_exit ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have ht_pos : t₀ < t_exit := by
        rcases eq_or_lt_of_le ht_mem.1.1 with h0 | hpos
        · exfalso; rw [← h0] at ht_mem
          rcases ht_mem.2 with hlo | hhi <;> linarith [hγ0.1, hγ0.2]
        · exact hpos
      have hbefore : ∀ t ∈ Set.Ico t₀ t_exit, 1 < r_sq t ∧ r_sq t < 9 := by
        intro t ht
        have hnotS : t ∉ S := fun hm ↦ (notMem_of_lt_csInf ht.2 hS_bdd) hm
        by_contra hbad
        push Not at hbad
        exact hnotS ⟨⟨ht.1, ht.2.le.trans ht_mem.1.2⟩,
          (le_or_gt (r_sq t) 1).imp id fun h1 ↦ hbad h1⟩
      have hIcc_bd : ∀ t ∈ Set.Icc t₀ t_exit, r_sq t ≤ 9 := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · have hne : (nhdsWithin t_exit (Set.Ico t₀ t_exit)).NeBot :=
            (right_nhdsWithin_Ioo_neBot ht_pos).mono
              (nhdsWithin_mono _ Set.Ioo_subset_Ico_self)
          exact le_of_tendsto (hr_sq_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun s hs ↦ (hbefore s hs).2.le)
        · exact (hbefore t ⟨ht.1, hlt⟩).2.le
      have hderiv_bd : ∀ t ∈ Set.Icc t₀ t_exit,
          ‖-2 * ε * (γ t).2 *
            (f.eval (γ t).1 * (γ t).2 + Real.sign (γ t).2 * g.eval (γ t).1)‖ ≤
            2 * |ε| * M_drift := by
        intro t ht
        have hsq := hIcc_bd t ht
        have hx_le : |(γ t).1| ≤ 3 := by
          rw [← Real.sqrt_sq_eq_abs]
          exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (γ t).2])).trans_eq
            (Real.sqrt_sq (by norm_num))
        have hy_le : |(γ t).2| ≤ 3 := by
          rw [← Real.sqrt_sq_eq_abs]
          exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (γ t).1])).trans_eq
            (Real.sqrt_sq (by norm_num))
        have hpert : |f.eval (γ t).1 * (γ t).2 + Real.sign (γ t).2 * g.eval (γ t).1| ≤
            Mf * 3 + Mg := by
          calc |f.eval (γ t).1 * (γ t).2 + Real.sign (γ t).2 * g.eval (γ t).1|
              ≤ |f.eval (γ t).1 * (γ t).2| + |Real.sign (γ t).2 * g.eval (γ t).1| :=
                abs_add_le _ _
            _ = |f.eval (γ t).1| * |(γ t).2| + |Real.sign (γ t).2| * |g.eval (γ t).1| := by
                rw [abs_mul, abs_mul]
            _ ≤ Mf * 3 + 1 * Mg := by
                gcongr
                · exact hf_bd _ hx_le
                · exact abs_real_sign_le_one _
                · exact hg_bd _ hx_le
            _ = Mf * 3 + Mg := by ring
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
        calc 2 * |ε| * |(γ t).2| *
              |f.eval (γ t).1 * (γ t).2 + Real.sign (γ t).2 * g.eval (γ t).1|
            ≤ 2 * |ε| * 3 * (Mf * 3 + Mg) := by gcongr
          _ = 2 * |ε| * M_drift := by dsimp [M_drift]; ring
      have hmvt := (convex_Icc t₀ t_exit).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ ↦ (hr_sq_deriv t).hasDerivWithinAt) hderiv_bd
        ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_pos.le)] at hmvt
      have hdrift_lt : 2 * |ε| * M_drift * (t_exit - t₀) < 1 := by
        have h1 : |ε| * (8 * Real.pi * (M_drift + 1)) < 1 :=
          (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi * (M_drift + 1))).mp hε_dr
        have h2 : t_exit - t₀ ≤ 4 * Real.pi := by linarith [ht_mem.1.2]
        have h3 : 2 * |ε| * M_drift * (t_exit - t₀) ≤ 2 * |ε| * M_drift * (4 * Real.pi) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have h4 : 2 * |ε| * M_drift * (4 * Real.pi) ≤ |ε| * (8 * Real.pi * (M_drift + 1)) := by
          nlinarith [abs_nonneg ε, Real.pi_pos]
        linarith
      have hdiff_lt : |r_sq t_exit - r_sq t₀| < 1 := hmvt.trans_lt hdrift_lt
      have hlo : (5 / 4 : ℝ) < r_sq t_exit := by linarith [(abs_lt.mp hdiff_lt).1, hγ0.1]
      have hhi : r_sq t_exit < 29 / 4 := by linarith [(abs_lt.mp hdiff_lt).2, hγ0.2]
      rcases ht_mem.2 with h1 | h9 <;> linarith
    by_contra hno_cross
    push Not at hno_cross
    have hy_ne_all : ∀ t ∈ Set.Icc t₀ (t₀ + 4 * Real.pi), (γ t).2 ≠ 0 := by
      intro t ht hy0
      have hann := hr_ann t ht
      have hx_sq : 1 < (γ t).1 ^ 2 ∧ (γ t).1 ^ 2 < 9 := by
        dsimp [r_sq] at hann; rw [hy0] at hann; simpa using hann
      have hax : |(γ t).1| ∈ Set.Icc (1 : ℝ) 3 := by
        constructor
        · have h1 := Real.sqrt_le_sqrt hx_sq.1.le
          rwa [Real.sqrt_one, Real.sqrt_sq_eq_abs] at h1
        · have h1 := Real.sqrt_le_sqrt (show (γ t).1 ^ 2 ≤ 3 ^ 2 by linarith [hx_sq.2])
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num)] at h1
      exact hno_cross t ht hy0 ((hcross ε hε_ne hε_c).1 (γ t).1 hax)
    let r' : ℝ → ℝ := fun t ↦ Real.sqrt (r_sq t)
    have hr'_cont : Continuous r' := hr_sq_cont.sqrt
    have hr'_mem : ∀ t ∈ Set.Icc t₀ (t₀ + 4 * Real.pi), r' t ∈ Set.Ioo (1 : ℝ) 3 := by
      intro t ht
      have ha := hr_ann t ht
      refine ⟨?_, ?_⟩
      · have h1 : Real.sqrt (1 ^ 2) < r' t := Real.sqrt_lt_sqrt (by norm_num) (by linarith [ha.1])
        rwa [Real.sqrt_sq (by norm_num)] at h1
      · have h2 : r' t < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith [ha.2])
        rwa [Real.sqrt_sq (by norm_num)] at h2
    have hunit0 : ((γ t₀).1 / r' t₀) ^ 2 + ((γ t₀).2 / r' t₀) ^ 2 = 1 := by
      have hr0_mem := hr'_mem t₀ ⟨le_rfl, by linarith [Real.pi_pos]⟩
      have hr0_ne : r' t₀ ≠ 0 := (by linarith [hr0_mem.1] : 0 < r' t₀).ne'
      have hsq0 : r' t₀ ^ 2 = (γ t₀).1 ^ 2 + (γ t₀).2 ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hr0_ne]; linarith
    obtain ⟨θ₀, _, hcos0, hsin0⟩ := exists_unit_cos_sin hunit0
    let Mω := 1 + (ε₁ / 1) * MA
    let Ω' : ℝ → ℝ := fun t ↦ -1 - (ε / (r' t) ^ 2) *
      ((γ t).1 * f.eval (γ t).1 * (γ t).2 + Real.sign (γ t).2 * (γ t).1 * g.eval (γ t).1)
    have hΩ'_bd : ∀ t ∈ Set.Icc t₀ (t₀ + 4 * Real.pi), -Mω ≤ Ω' t ∧ Ω' t ≤ -1 / 2 := by
      intro t ht
      have hrm := hr'_mem t ht
      have hr_pos : 0 < r' t := by linarith [hrm.1]
      have hsq_le : (γ t).1 ^ 2 + (γ t).2 ^ 2 ≤ 3 ^ 2 := by linarith [(hr_ann t ht).2]
      have hc := hcart_bd (γ t).1 (γ t).2 hsq_le
      have hdiv_le : |(ε / (r' t) ^ 2) * ((γ t).1 * f.eval (γ t).1 * (γ t).2 +
          Real.sign (γ t).2 * (γ t).1 * g.eval (γ t).1)| ≤ (ε₁ / 1) * MA := by
        rw [abs_mul, abs_div, abs_pow, abs_of_pos hr_pos]
        have hnum : |ε| * |(γ t).1 * f.eval (γ t).1 * (γ t).2 +
            Real.sign (γ t).2 * (γ t).1 * g.eval (γ t).1| ≤ ε₁ * (r' t * MA) :=
          mul_le_mul hε₁_lt.le hc (abs_nonneg _) hε₁.le
        calc |ε| / (r' t) ^ 2 * |(γ t).1 * f.eval (γ t).1 * (γ t).2 +
              Real.sign (γ t).2 * (γ t).1 * g.eval (γ t).1|
            = (|ε| * |(γ t).1 * f.eval (γ t).1 * (γ t).2 +
                Real.sign (γ t).2 * (γ t).1 * g.eval (γ t).1|) / (r' t) ^ 2 := by ring
          _ ≤ (ε₁ * (r' t * MA)) / (r' t) ^ 2 :=
              div_le_div₀ (by positivity) hnum (sq_pos_of_pos hr_pos) le_rfl
          _ = (ε₁ * MA) / r' t := by rw [sq]; field_simp [hr_pos.ne']
          _ ≤ (ε₁ * MA) / 1 := div_le_div₀ (by positivity) le_rfl one_pos hrm.1.le
          _ = (ε₁ / 1) * MA := by ring
      have hdiv_half : |(ε / (r' t) ^ 2) * ((γ t).1 * f.eval (γ t).1 * (γ t).2 +
          Real.sign (γ t).2 * (γ t).1 * g.eval (γ t).1)| ≤ 1 / 2 := by
        rw [abs_mul, abs_div, abs_pow, abs_of_pos hr_pos]
        have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (MA + 1))).mp hε_ma
        have hnum : |ε| * |(γ t).1 * f.eval (γ t).1 * (γ t).2 +
            Real.sign (γ t).2 * (γ t).1 * g.eval (γ t).1| ≤ (1 / 2) * (r' t * 1) := by
          have h1 : |ε| * |(γ t).1 * f.eval (γ t).1 * (γ t).2 +
              Real.sign (γ t).2 * (γ t).1 * g.eval (γ t).1| ≤ |ε| * (r' t * MA) :=
            mul_le_mul_of_nonneg_left hc (abs_nonneg _)
          have h2 : |ε| * MA ≤ 1 / 2 := by nlinarith [abs_nonneg ε]
          calc |ε| * |(γ t).1 * f.eval (γ t).1 * (γ t).2 +
                Real.sign (γ t).2 * (γ t).1 * g.eval (γ t).1|
              ≤ |ε| * (r' t * MA) := h1
            _ = r' t * (|ε| * MA) := by ring
            _ ≤ r' t * (1 / 2) := mul_le_mul_of_nonneg_left h2 hr_pos.le
            _ = (1 / 2) * (r' t * 1) := by ring
        calc |ε| / (r' t) ^ 2 * |(γ t).1 * f.eval (γ t).1 * (γ t).2 +
              Real.sign (γ t).2 * (γ t).1 * g.eval (γ t).1|
            = (|ε| * |(γ t).1 * f.eval (γ t).1 * (γ t).2 +
                Real.sign (γ t).2 * (γ t).1 * g.eval (γ t).1|) / (r' t) ^ 2 := by ring
          _ ≤ ((1 / 2) * (r' t * 1)) / (r' t) ^ 2 :=
              div_le_div₀ (by positivity) hnum (sq_pos_of_pos hr_pos) le_rfl
          _ = 1 / (2 * r' t) := by rw [sq]; field_simp [hr_pos.ne']
          _ ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [hrm.1]
      dsimp [Ω', Mω]
      exact ⟨by linarith [(abs_le.mp hdiv_le).2], by linarith [(abs_le.mp hdiv_half).1]⟩
    have hΩ'_cont : ContinuousOn Ω' (Set.Icc t₀ (t₀ + 4 * Real.pi)) := by
      have hsgn_const : ∀ t ∈ Set.Icc t₀ (t₀ + 4 * Real.pi),
          Real.sign (γ t).2 = Real.sign (γ t₀).2 := by
        intro t ht
        have hpos_mem : (γ t₀).2 ≠ 0 := hy_ne_all t₀ ⟨le_rfl, by linarith [Real.pi_pos]⟩
        by_contra hsgn_ne
        have hsame_sign : ¬ (0 < (γ t).2 ↔ 0 < (γ t₀).2) := by
          intro hiff
          rcases lt_or_gt_of_ne (hy_ne_all t ht) with ht_neg | ht_pos
          · have h0_neg : (γ t₀).2 < 0 := by
              by_contra h0_ge
              have h0_pos : 0 < (γ t₀).2 := lt_of_le_of_ne (not_lt.mp h0_ge) hpos_mem.symm
              linarith [hiff.mpr h0_pos]
            exact hsgn_ne (by rw [Real.sign_of_neg ht_neg, Real.sign_of_neg h0_neg])
          · have h0_pos : 0 < (γ t₀).2 := hiff.mp ht_pos
            exact hsgn_ne (by rw [Real.sign_of_pos ht_pos, Real.sign_of_pos h0_pos])
        have h0_between : (0 : ℝ) ∈ Set.uIcc (γ t₀).2 (γ t).2 := by
          rw [Set.mem_uIcc]
          rcases lt_or_gt_of_ne hpos_mem with h0n | h0p
          · exact Or.inl ⟨h0n.le,
              not_lt.mp fun htn ↦ hsame_sign ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
          · exact Or.inr ⟨not_lt.mp fun htp ↦
              hsame_sign ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, h0p.le⟩
        obtain ⟨s, hs_mem, hs0⟩ := intermediate_value_uIcc
          (continuous_snd.comp hγ_sol.1).continuousOn h0_between
        have hs_Icc : s ∈ Set.Icc t₀ (t₀ + 4 * Real.pi) :=
          Set.uIcc_subset_Icc ⟨le_rfl, by linarith [Real.pi_pos]⟩ ht hs_mem
        exact hy_ne_all s hs_Icc hs0
      have hc : ContinuousOn (fun t ↦ -1 - (ε / (r' t) ^ 2) *
          ((γ t).1 * f.eval (γ t).1 * (γ t).2 +
            Real.sign (γ t₀).2 * (γ t).1 * g.eval (γ t).1)) (Set.Icc t₀ (t₀ + 4 * Real.pi)) :=
        continuousOn_const.sub ((continuousOn_const.div (hr'_cont.pow 2).continuousOn
          fun t ht ↦ pow_ne_zero 2 (by linarith [(hr'_mem t ht).1])).mul
          ((((continuous_fst.comp hγ_sol.1).mul
            (f.continuous.comp (continuous_fst.comp hγ_sol.1))).mul
            (continuous_snd.comp hγ_sol.1)).add
            ((continuous_const.mul (continuous_fst.comp hγ_sol.1)).mul
              (g.continuous.comp (continuous_fst.comp hγ_sol.1)))).continuousOn)
      exact hc.congr fun t ht ↦ by dsimp [Ω']; rw [hsgn_const t ht]
    have hΩ'_intOn : IntegrableOn Ω' (Set.uIcc t₀ (t₀ + 4 * Real.pi)) volume := by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
      exact hΩ'_cont.integrableOn_Icc
    have hΩ'_int : IntervalIntegrable Ω' volume t₀ (t₀ + 4 * Real.pi) :=
      hΩ'_cont.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
    let θ' : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in t₀..t, Ω' s
    have hθ'_cont : ContinuousOn θ' (Set.Icc t₀ (t₀ + 4 * Real.pi)) := by
      have hc := intervalIntegral.continuousOn_primitive_interval hΩ'_intOn
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hc
      exact continuousOn_const.add hc
    have hderiv_Ioo : ∀ t ∈ Set.Ioo t₀ (t₀ + 4 * Real.pi),
        HasDerivAt (fun s ↦ (γ s).1) (lienardVectorField f g ε (γ t)).1 t ∧
        HasDerivAt (fun s ↦ (γ s).2) (lienardVectorField f g ε (γ t)).2 t ∧
        HasDerivAt θ' (Ω' t) t := by
      intro t ht
      have ht_Icc : t ∈ Set.Icc t₀ (t₀ + 4 * Real.pi) := Set.Ioo_subset_Icc_self ht
      obtain ⟨hd1, hd2⟩ := lienard_snd_ne_zero_hasDerivAt hγ_sol (hy_ne_all t ht_Icc)
      refine ⟨hd1, hd2, ?_⟩
      have hIoo : Set.Ioo t₀ (t₀ + 4 * Real.pi) ⊆ Set.Icc t₀ (t₀ + 4 * Real.pi) :=
        Set.Ioo_subset_Icc_self
      have hΩ'_int_t : IntervalIntegrable Ω' volume t₀ t :=
        (hΩ'_cont.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
      have hprim := intervalIntegral.integral_hasDerivAt_right hΩ'_int_t
        ((hΩ'_cont.mono hIoo).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        ((hΩ'_cont.mono hIoo).continuousAt (Ioo_mem_nhds ht.1 ht.2))
      simpa [θ'] using hprim.const_add θ₀
    let u : ℝ → ℝ := fun t ↦ (γ t).1 * Real.sin (θ' t) - (γ t).2 * Real.cos (θ' t)
    let v : ℝ → ℝ := fun t ↦ (γ t).1 * Real.cos (θ' t) + (γ t).2 * Real.sin (θ' t)
    have hu_cont : ContinuousOn u (Set.Icc t₀ (t₀ + 4 * Real.pi)) :=
      ((continuous_fst.comp hγ_sol.1).continuousOn.mul (Real.continuous_sin.continuousOn.comp
        hθ'_cont (fun _ _ ↦ Set.mem_univ _))).sub
        ((continuous_snd.comp hγ_sol.1).continuousOn.mul (Real.continuous_cos.continuousOn.comp
          hθ'_cont (fun _ _ ↦ Set.mem_univ _)))
    have hv_cont : ContinuousOn v (Set.Icc t₀ (t₀ + 4 * Real.pi)) :=
      ((continuous_fst.comp hγ_sol.1).continuousOn.mul (Real.continuous_cos.continuousOn.comp
        hθ'_cont (fun _ _ ↦ Set.mem_univ _))).add
        ((continuous_snd.comp hγ_sol.1).continuousOn.mul (Real.continuous_sin.continuousOn.comp
          hθ'_cont (fun _ _ ↦ Set.mem_univ _)))
    let A_u : ℝ → ℝ := fun t ↦
      -(ε * (f.eval (γ t).1 * (γ t).2 + Real.sign (γ t).2 * g.eval (γ t).1) * (γ t).2) /
        (r' t) ^ 2
    have hA_u_bd : ∀ t ∈ Set.Ioo t₀ (t₀ + 4 * Real.pi), |A_u t| ≤ 1 := by
      intro t ht
      have hrm := hr'_mem t (Set.Ioo_subset_Icc_self ht)
      have hr_pos : 0 < r' t := by linarith [hrm.1]
      have hy_le : |(γ t).2| ≤ r' t := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg (γ t).1))
      have hpert : |f.eval (γ t).1 * (γ t).2 + Real.sign (γ t).2 * g.eval (γ t).1| ≤ MA := by
        have hr_ne : r' t ≠ 0 := hr_pos.ne'
        have hsq_t : r' t ^ 2 = (γ t).1 ^ 2 + (γ t).2 ^ 2 := Real.sq_sqrt (by positivity)
        have hu_t : ((γ t).1 / r' t) ^ 2 + ((γ t).2 / r' t) ^ 2 = 1 := by
          field_simp [hr_ne]; linarith
        obtain ⟨φ, _, hcosφ, hsinφ⟩ := exists_unit_cos_sin hu_t
        have hbd := hMA_bd (r' t) φ (Set.Ioo_subset_Icc_self hrm)
        rw [polarPerturbation_apply, show r' t * Real.cos φ = (γ t).1 from by
          rw [hcosφ]; field_simp [hr_ne], show r' t * Real.sin φ = (γ t).2 from by
          rw [hsinφ]; field_simp [hr_ne]] at hbd
        exact hbd
      have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (MA + 1))).mp hε_ma
      have hε_ma_le : |ε| * MA ≤ 1 / 2 := by nlinarith [abs_nonneg ε]
      dsimp [A_u]
      rw [abs_div, abs_neg, abs_mul, abs_mul, abs_pow, abs_of_pos hr_pos]
      have hnum : |ε| * |f.eval (γ t).1 * (γ t).2 + Real.sign (γ t).2 * g.eval (γ t).1| *
          |(γ t).2| ≤ (1 / 2) * r' t := by
        calc |ε| * |f.eval (γ t).1 * (γ t).2 + Real.sign (γ t).2 * g.eval (γ t).1| * |(γ t).2|
            ≤ |ε| * MA * r' t :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpert (abs_nonneg _)) hy_le
                (abs_nonneg _) (mul_nonneg (abs_nonneg _) hMA)
          _ = r' t * (|ε| * MA) := by ring
          _ ≤ r' t * (1 / 2) := mul_le_mul_of_nonneg_left hε_ma_le hr_pos.le
          _ = (1 / 2) * r' t := by ring
      calc |ε| * |f.eval (γ t).1 * (γ t).2 + Real.sign (γ t).2 * g.eval (γ t).1| * |(γ t).2| /
            r' t ^ 2
          ≤ ((1 / 2) * r' t) / r' t ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos hr_pos) le_rfl
        _ = 1 / (2 * r' t) := by rw [sq]; field_simp [hr_pos.ne']
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith [hrm.1]
    have hu_deriv : ∀ t ∈ Set.Ioo t₀ (t₀ + 4 * Real.pi), HasDerivAt u (A_u t * u t) t := by
      intro t ht
      obtain ⟨hγd1, hγd2, hθd⟩ := hderiv_Ioo t ht
      have h1 := hγd1.mul ((Real.hasDerivAt_sin (θ' t)).comp t hθd)
      have h2 := hγd2.mul ((Real.hasDerivAt_cos (θ' t)).comp t hθd)
      refine (h1.sub h2).congr_deriv ?_
      have hrm := hr'_mem t (Set.Ioo_subset_Icc_self ht)
      have hr_ne : r' t ≠ 0 := (by linarith [hrm.1] : 0 < r' t).ne'
      have hsq : r' t ^ 2 = (γ t).1 ^ 2 + (γ t).2 ^ 2 := Real.sq_sqrt (by positivity)
      change (lienardVectorField f g ε (γ t)).1 * Real.sin (θ' t) +
          (γ t).1 * (Real.cos (θ' t) * Ω' t) -
        ((lienardVectorField f g ε (γ t)).2 * Real.cos (θ' t) +
          (γ t).2 * (-Real.sin (θ' t) * Ω' t)) = A_u t * u t
      rw [lienardVectorField_apply]
      dsimp [Ω', A_u, u]
      field_simp [hr_ne]
      rw [hsq]
      ring
    have hu0 : u t₀ = 0 := by
      dsimp [u, θ']; simp only [intervalIntegral.integral_same, add_zero]
      have hr0_ne : r' t₀ ≠ 0 := (by linarith [(hr'_mem t₀ ⟨le_rfl,
        by linarith [Real.pi_pos]⟩).1] : 0 < r' t₀).ne'
      rw [hcos0, hsin0]; field_simp [hr0_ne]; ring
    have hu_zero : ∀ t ∈ Set.Icc t₀ (t₀ + 4 * Real.pi), u t = 0 := by
      refine gronwall_unique_of_lip (K := 1) (by linarith [Real.pi_pos]) hu_cont
        continuousOn_const hu0 (v := fun t r ↦ A_u t * r) hu_deriv
        (fun s _ ↦ by simpa using hasDerivAt_const s 0) (fun t ht ↦ ?_)
      simp only [mul_zero, sub_zero, abs_mul]
      exact mul_le_mul_of_nonneg_right (hA_u_bd t ht) (abs_nonneg _)
    have hv_sq : ∀ t ∈ Set.Icc t₀ (t₀ + 4 * Real.pi), v t ^ 2 = r' t ^ 2 := by
      intro t ht
      have h1 : u t ^ 2 + v t ^ 2 = r' t ^ 2 := by
        dsimp [u, v]
        calc ((γ t).1 * Real.sin (θ' t) - (γ t).2 * Real.cos (θ' t)) ^ 2 +
              ((γ t).1 * Real.cos (θ' t) + (γ t).2 * Real.sin (θ' t)) ^ 2
            = ((γ t).1 ^ 2 + (γ t).2 ^ 2) *
                (Real.sin (θ' t) ^ 2 + Real.cos (θ' t) ^ 2) := by ring
          _ = r' t ^ 2 := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
            exact (Real.sq_sqrt (by positivity)).symm
      rw [hu_zero t ht, zero_pow (by norm_num : 2 ≠ 0), zero_add] at h1
      exact h1
    have hv0 : v t₀ = r' t₀ := by
      dsimp [v, θ']; simp only [intervalIntegral.integral_same, add_zero]
      have hr0_ne : r' t₀ ≠ 0 := (by linarith only [(hr'_mem t₀ ⟨le_rfl,
        by linarith only [Real.pi_pos]⟩).1] : 0 < r' t₀).ne'
      have hsq0 : r' t₀ ^ 2 = (γ t₀).1 ^ 2 + (γ t₀).2 ^ 2 := Real.sq_sqrt (by positivity)
      rw [hcos0, hsin0]
      calc (γ t₀).1 * ((γ t₀).1 / r' t₀) + (γ t₀).2 * ((γ t₀).2 / r' t₀)
          = ((γ t₀).1 ^ 2 + (γ t₀).2 ^ 2) / r' t₀ := by ring
        _ = r' t₀ ^ 2 / r' t₀ := by rw [hsq0]
        _ = r' t₀ := by field_simp [hr0_ne]
    have hv_pos : ∀ t ∈ Set.Icc t₀ (t₀ + 4 * Real.pi), v t = r' t := by
      intro t ht
      by_contra hne
      have hneg : v t = -r' t :=
        (sq_eq_sq_iff_eq_or_eq_neg.mp (hv_sq t ht)).resolve_left hne
      have hr_t_pos : 1 < r' t := (hr'_mem t ht).1
      have hvt_neg : v t < 0 := by linarith only [hneg, hr_t_pos]
      have hr_0_pos : 1 < r' t₀ := (hr'_mem t₀ ⟨le_rfl, by linarith only [Real.pi_pos]⟩).1
      have hv0_pos : 0 < v t₀ := by linarith only [hv0, hr_0_pos]
      obtain ⟨s₀, hs₀_mem, hs₀⟩ := intermediate_value_uIcc
        (hv_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, by linarith only [Real.pi_pos]⟩ ht))
        (Set.mem_uIcc.mpr (Or.inr ⟨hvt_neg.le, hv0_pos.le⟩))
      have hs₀_Icc := Set.uIcc_subset_Icc ⟨le_rfl, by linarith only [Real.pi_pos]⟩ ht hs₀_mem
      have hsq0 := hv_sq s₀ hs₀_Icc
      rw [hs₀, zero_pow (by norm_num : 2 ≠ 0)] at hsq0
      have hrs₀_pos : 0 < r' s₀ := by linarith only [(hr'_mem s₀ hs₀_Icc).1]
      exact hrs₀_pos.ne' (sq_eq_zero_iff.mp hsq0.symm)
    have hθ_end : θ' (t₀ + 4 * Real.pi) ≤ θ₀ - 2 * Real.pi := by
      have hmono : (∫ s in t₀..(t₀ + 4 * Real.pi), Ω' s) ≤
          ∫ _ in t₀..(t₀ + 4 * Real.pi), (-1 / 2 : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hΩ'_int
          intervalIntegrable_const (fun s hs ↦ (hΩ'_bd s hs).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      dsimp [θ']; linarith
    let k : ℤ := ⌊θ₀ / Real.pi⌋
    have hk_le : (k : ℝ) * Real.pi ≤ θ₀ := by
      have := Int.floor_le (θ₀ / Real.pi); rwa [le_div_iff₀ Real.pi_pos] at this
    have hk_gt : θ₀ - Real.pi < (k : ℝ) * Real.pi := by
      have := Int.lt_floor_add_one (θ₀ / Real.pi)
      rw [div_lt_iff₀ Real.pi_pos] at this
      linarith
    have hk_mem : (k : ℝ) * Real.pi ∈ Set.Icc (θ' (t₀ + 4 * Real.pi)) (θ' t₀) := by
      have hθ0_eq : θ' t₀ = θ₀ := by simp [θ']
      rw [hθ0_eq]
      exact ⟨by linarith [Real.pi_pos], hk_le⟩
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos])
      hθ'_cont hk_mem
    have hy1_eq : (γ t₁).2 = r' t₁ * Real.sin (θ' t₁) := by
      have hut := hu_zero t₁ ht₁_mem
      have hvt := hv_pos t₁ ht₁_mem
      dsimp [u, v] at hut hvt
      calc (γ t₁).2 = (γ t₁).2 * (Real.sin (θ' t₁) ^ 2 + Real.cos (θ' t₁) ^ 2) := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = ((γ t₁).1 * Real.cos (θ' t₁) + (γ t₁).2 * Real.sin (θ' t₁)) * Real.sin (θ' t₁) -
            ((γ t₁).1 * Real.sin (θ' t₁) - (γ t₁).2 * Real.cos (θ' t₁)) * Real.cos (θ' t₁) := by
            ring
        _ = r' t₁ * Real.sin (θ' t₁) := by rw [hvt, hut]; ring
    have hy1_zero : (γ t₁).2 = 0 := by
      rw [hy1_eq, ht₁_eq, Real.sin_int_mul_pi, mul_zero]
    exact hy_ne_all t₁ ht₁_mem hy1_zero

/-- **Proposition 2 (Full polynomial-choice statement, `\label{proph3}`, `main.tex:279-302`)**:
For every $n \ge 1$ and $m \ge 1$, the coefficients of $f$ and $g$ can be chosen with $\deg f = n$
and $\deg g = m$ such that $F_0$ achieves the maximal positive root count
$\lfloor n/2 \rfloor + \lfloor m/2 \rfloor + 1$ and every positive zero $a > 0$ of $F_0$ admits
an isolating open neighborhood $(u, v) \subset (0, \infty)$ with $F_0(z) \neq 0$ for all
$z \in [u, v] \setminus \{a\}$ and nonzero Brouwer degree $d_B(F_0, (u, v), 0) \neq 0$. -/
theorem prop_h3_exists_polys_brouwer_degree {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ f g : ℝ[X],
      f.natDegree = n ∧
      g.natDegree = m ∧
      (averagedPoly f g).roots.countP (0 < ·) = n / 2 + m / 2 + 1 ∧
      ∀ a : ℝ, 0 < a → averagedFunc f g a = 0 →
        ∃ u v : ℝ, 0 < u ∧ a ∈ Set.Ioo u v ∧
          (∀ z ∈ Set.Icc u v \ {a}, averagedFunc f g z ≠ 0) ∧
          Dynamics.brouwerDegree1D (averagedFunc f g) (Set.Ioo u v) 0 ≠ 0 := by
  obtain ⟨f, g, hf_deg, hg_deg, N, r, hN, hr_mono, hr_pos, hfa, hd, hf', hcount⟩ :=
    exists_polys_exact_simple_pos_roots_averagedFunc hn hm
  have hN_pos : 0 < N := by omega
  have hP_ne : averagedPoly f g ≠ 0 := by
    intro h0
    have hz := hf' ⟨0, hN_pos⟩
    simp [h0] at hz
  refine ⟨f, g, hf_deg, hg_deg, hN ▸ hcount, fun a ha_pos ha0 ↦ ?_⟩
  let Rimg : Finset ℝ := (Finset.univ : Finset (Fin N)).image r
  have ha_mem : a ∈ Rimg := by
    by_contra ha_not
    let S : Finset ℝ := insert a Rimg
    have hS_sub : S ⊆ ((averagedPoly f g).roots.filter (0 < ·)).toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Multiset.mem_filter]
      rcases Finset.mem_insert.mp hx with hxa | hx_img
      · rw [hxa]
        have hroot : (averagedPoly f g).IsRoot a := by
          rw [Polynomial.IsRoot, ← averagedFunc_eq_eval_averagedPoly ha_pos]
          exact ha0
        exact ⟨(Polynomial.mem_roots hP_ne).mpr hroot, ha_pos⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx_img
        have hroot : (averagedPoly f g).IsRoot (r k) := by
          rw [Polynomial.IsRoot, ← averagedFunc_eq_eval_averagedPoly (hr_pos k)]
          exact hfa k
        exact ⟨(Polynomial.mem_roots hP_ne).mpr hroot, hr_pos k⟩
    have hS_card : S.card = N + 1 := by
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_image_of_injective _ hr_mono.injective,
        Finset.card_fin]
    have hcard_le : S.card ≤ N := by
      calc S.card ≤ ((averagedPoly f g).roots.filter (0 < ·)).toFinset.card :=
            Finset.card_le_card hS_sub
        _ ≤ ((averagedPoly f g).roots.filter (0 < ·)).card := Multiset.toFinset_card_le _
        _ = (averagedPoly f g).roots.countP (0 < ·) :=
            (Multiset.countP_eq_card_filter (0 < ·) (averagedPoly f g).roots).symm
        _ = N := hcount
    omega
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha_mem
  exact prop_h3_brouwer_degree_ne_zero (hr_pos k) (hfa k) (hd k) (hf' k)

end Papers.arxiv_2307_09599

