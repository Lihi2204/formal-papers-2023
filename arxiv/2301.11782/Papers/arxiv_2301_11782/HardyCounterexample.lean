module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Broucke, Athanasios Kouroupis,
   Karl-Mikael Perfekt, "A note on Bohr’s theorem for Beurling integer systems",
   arXiv:2301.11782, https://arxiv.org/abs/2301.11782v1, DOI:
   https://doi.org/10.1007/s00208-023-02756-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.Beurling.Bohr
public import PaperLib.NumberTheory.LSeries.Beurling.Zeta
public import Papers.arxiv_2301_11782.Hardy

/-!
# Hardy-Space Counterexample to Helson's Conjecture for Beurling Systems

This module formalizes the Hardy-space analysis, reciprocal Beurling zeta convergence, explicit
outer-zero counterexample family, and conditional refutation of Helson's conjecture from Section 3
of Broucke--Kouroupis--Perfekt (`arXiv:2301.11782`, `D12.tex`):

* **Shifted Möbius and zeta coefficients in $\mathcal{H}_P^2$**: for any Beurling prime set $P$
  with $\sigma_c(\zeta_P) \le 1$ and any $\varepsilon > 0$, the shifted zeta coefficients
  $g_\varepsilon(\nu) = \nu^{-(1/2 + \varepsilon)}$ and shifted Möbius coefficients
  $a_\varepsilon(\nu) = \mu_P(\nu)\nu^{-(1/2 + \varepsilon)}$ satisfy $g_\varepsilon,
  a_\varepsilon, g_\varepsilon \star g_\varepsilon, a_\varepsilon \star a_\varepsilon \in
  \mathcal{H}_P^2$ and $a_\varepsilon \star g_\varepsilon = \delta_1$, whence $a_\varepsilon$ is
  outer in $\mathcal{H}_P^2$ (`Papers.arxiv_2301_11782.isOuter_shiftedMoebiusCoeff`), with
  concrete sharpness and active witnesses on `Beurling.ordinaryPrimeSet`.
* **Zero-order reciprocal zeta convergence and outer-zero counterexamples**: when a Bohr-spaced
  Beurling prime sequence $q$ with $\sigma_c(\zeta_q) \le 1$ admits a holomorphic extension $G$ of
  $\zeta_q(s)^{-1}$ to $\{\mathrm{Re}(s) > 1/2\}$ of zero polynomial vertical growth order, the
  Möbius Dirichlet series $\sum_{n=0}^\infty \mu_q(\nu_n)\nu_n^{-s}$ converges to $G(s)$ on
  $\{\mathrm{Re}(s) > 1/2\}$. When $G(1) = 0$ (in particular when $\zeta_q(s) = s e^{Z(s)} /
  (s - 1)$ with $Z(\sigma + i t) = O(\sqrt{\log(|t| + 2)})$), for every $\varepsilon \in (0, 1/2)$
  the shifted Möbius series $f(s) = 1 / \zeta_q(s + 1/2 + \varepsilon)$ defines an outer element of
  $\mathcal{H}_q^2$ whose generalized Dirichlet series converges on $\{\mathrm{Re}(s) > 0\}$ (with
  abscissa $\le -\varepsilon$) and vanishes at $s = 1/2 - \varepsilon > 0$, refuting
  `Beurling.HelsonPropertyFor`.

## Main declarations

- `Papers.arxiv_2301_11782.shiftedMoebiusCoeff`, `Papers.arxiv_2301_11782.shiftedZetaCoeff`,
  `Papers.arxiv_2301_11782.memHardyH2_shiftedZetaCoeff`,
  `Papers.arxiv_2301_11782.not_memHardyH2_shiftedZetaCoeff_ordinaryPrimeSet_zero`,
  `Papers.arxiv_2301_11782.memHardyH2_mulConv_shiftedZetaCoeff`,
  `Papers.arxiv_2301_11782.memHardyH2_shiftedMoebiusCoeff`,
  `Papers.arxiv_2301_11782.memHardyH2_mulConv_shiftedMoebiusCoeff`,
  `Papers.arxiv_2301_11782.mulConv_shiftedMoebiusCoeff_shiftedZetaCoeff`,
  `Papers.arxiv_2301_11782.isOuter_shiftedMoebiusCoeff`,
  `Papers.arxiv_2301_11782.isOuter_shiftedMoebiusCoeff_ordinaryPrimeSet`
- `Papers.arxiv_2301_11782.genDirichletConverges_moebius_of_zeroOrder`,
  `Papers.arxiv_2301_11782.genDirichletSum_moebius_eq_of_zeroOrder`,
  `Papers.arxiv_2301_11782.genAbscissaConv_moebius_le_half_of_zeroOrder`,
  `Papers.arxiv_2301_11782.exists_recipZeta_zeroOrder_of_expZ`
- `Papers.arxiv_2301_11782.genDirichletConverges_shiftedMoebiusCoeff_of_zeroOrder`,
  `Papers.arxiv_2301_11782.genDirichletSum_shiftedMoebiusCoeff_eq_of_zeroOrder`,
  `Papers.arxiv_2301_11782.genAbscissaConv_shiftedMoebiusCoeff_le_of_zeroOrder`,
  `Papers.arxiv_2301_11782.isOuter_and_genDirichletSum_shiftedMoebiusCoeff_eq_zero_of_zeroOrder`,
  `Papers.arxiv_2301_11782.isOuter_and_genDirichletSum_shiftedMoebiusCoeff_eq_zero_of_expZ`,
  `Papers.arxiv_2301_11782.not_helsonPropertyFor_of_zeroOrder`,
  `Papers.arxiv_2301_11782.not_helsonPropertyFor_of_expZ`

## Source correspondence

- `D12.tex`, Section 1 lines 169--173 (`\eqref{eq:fdef}`) and
  Section 3 lines 406--440:
  - `\eqref{eq:fdef}` and lines 424--428 ($f, f^2, 1/f, 1/f^2 \in \mathcal{H}_q^2$, outerness of
    $f(s) = 1 / \zeta_q(s + 1/2 + \varepsilon)$ for $0 < \varepsilon < 1/2$, and zero at
    $s = 1/2 - \varepsilon$).
  - Unnumbered Proposition, lines 429--439 (convergence of $1 / \zeta_q$ on $\{\mathrm{Re}(s) >
    1/2\}$ via zero-order vertical growth and Bohr's condition).
  - Conditional refutation of Helson's Conjecture (lines 419--428).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11782

open PaperLib.Beurling Complex Filter Finset Set
open scoped Topology

/-! ### 1. Shifted Zeta and Shifted Möbius Coefficients and Outerness in $\mathcal{H}_P^2$ -/

private lemma ofReal_pos_cpow_eq_cexp {x : ℝ} (hx : 0 < x) (z : ℂ) :
    ((x : ℝ) : ℂ) ^ z = Complex.exp ((Real.log x : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]

private lemma ofReal_mul_cpow_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x * y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z * (y : ℂ) ^ z := by
  rw [ofReal_pos_cpow_eq_cexp (mul_pos hx hy), ofReal_pos_cpow_eq_cexp hx,
    ofReal_pos_cpow_eq_cexp hy, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add, add_mul,
    Complex.exp_add]

/-- Shifted Beurling Möbius coefficients $a_\varepsilon(\nu) = \mu_P(\nu)\nu^{-(1/2 + \varepsilon)}$
on $\mathbb{N}_P$. -/
noncomputable def shiftedMoebiusCoeff (P : Set ℝ) (ε : ℝ) (ν : integers P) : ℂ :=
  moebius P ν * ((ν : ℝ) : ℂ) ^ (-((1 / 2 + ε : ℝ) : ℂ))

/-- Definitional unfolding of `shiftedMoebiusCoeff`. -/
theorem shiftedMoebiusCoeff_def (P : Set ℝ) (ε : ℝ) (ν : integers P) :
    shiftedMoebiusCoeff P ε ν =
      moebius P ν * ((ν : ℝ) : ℂ) ^ (-((1 / 2 + ε : ℝ) : ℂ)) := by rfl

@[grind =]
theorem shiftedMoebiusCoeff_apply (P : Set ℝ) (ε : ℝ) (ν : integers P) :
    shiftedMoebiusCoeff P ε ν =
      moebius P ν * ((ν : ℝ) : ℂ) ^ (-((1 / 2 + ε : ℝ) : ℂ)) := by rfl

/-- Shifted Beurling zeta coefficients $g_\varepsilon(\nu) = \nu^{-(1/2 + \varepsilon)}$ on
$\mathbb{N}_P$. -/
noncomputable def shiftedZetaCoeff (P : Set ℝ) (ε : ℝ) (ν : integers P) : ℂ :=
  ((ν : ℝ) : ℂ) ^ (-((1 / 2 + ε : ℝ) : ℂ))

/-- Definitional unfolding of `shiftedZetaCoeff`. -/
theorem shiftedZetaCoeff_def (P : Set ℝ) (ε : ℝ) (ν : integers P) :
    shiftedZetaCoeff P ε ν = ((ν : ℝ) : ℂ) ^ (-((1 / 2 + ε : ℝ) : ℂ)) := by rfl

@[grind =]
theorem shiftedZetaCoeff_apply (P : Set ℝ) (ε : ℝ) (ν : integers P) :
    shiftedZetaCoeff P ε ν = ((ν : ℝ) : ℂ) ^ (-((1 / 2 + ε : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem shiftedZetaCoeff_one (P : Set ℝ) (ε : ℝ) : shiftedZetaCoeff P ε 1 = 1 := by
  simp [shiftedZetaCoeff_def]

/-- Evaluation of `shiftedMoebiusCoeff` at the multiplicative unit $1 \in \mathbb{N}_P$
for a Beurling prime set $P$. -/
@[grind =]
theorem shiftedMoebiusCoeff_one {P : Set ℝ} (hP : IsPrimeSet P) (ε : ℝ) :
    shiftedMoebiusCoeff P ε 1 = 1 := by
  rw [shiftedMoebiusCoeff_def, moebius_one hP]; simp

/-- For a Beurling prime set $P$, `shiftedZetaCoeff P ε ν` equals the real power
$\nu^{-(1/2 + \varepsilon)}$ coerced to $\mathbb{C}$. -/
theorem shiftedZetaCoeff_eq_ofReal_rpow {P : Set ℝ} (hP : IsPrimeSet P) (ε : ℝ)
    (ν : integers P) :
    shiftedZetaCoeff P ε ν = (((ν : ℝ) ^ (-(1 / 2 + ε)) : ℝ) : ℂ) := by
  rw [shiftedZetaCoeff_def, ← Complex.ofReal_neg,
    Complex.ofReal_cpow (hP.pos_of_mem_integers ν.2).le]

/-- Norm of `shiftedZetaCoeff` for a Beurling prime set $P$. -/
theorem norm_shiftedZetaCoeff {P : Set ℝ} (hP : IsPrimeSet P) (ε : ℝ) (ν : integers P) :
    ‖shiftedZetaCoeff P ε ν‖ = (ν : ℝ) ^ (-(1 / 2 + ε)) := by
  rw [shiftedZetaCoeff_def, Complex.norm_cpow_eq_rpow_re_of_pos (hP.pos_of_mem_integers ν.2),
    neg_re, Complex.ofReal_re]

/-- Pointwise norm domination $\lVert a_\varepsilon(\nu) \rVert \le
\lVert g_\varepsilon(\nu) \rVert$ for all $P \subseteq \mathbb{R}$, $\varepsilon \in \mathbb{R}$,
and $\nu \in \mathbb{N}_P$. -/
theorem norm_shiftedMoebiusCoeff_le (P : Set ℝ) (ε : ℝ) (ν : integers P) :
    ‖shiftedMoebiusCoeff P ε ν‖ ≤ ‖shiftedZetaCoeff P ε ν‖ := by
  rw [shiftedMoebiusCoeff_def, shiftedZetaCoeff_def, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le_one P ν)

private lemma norm_shiftedZetaCoeff_sq {P : Set ℝ} (hP : IsPrimeSet P) (ε : ℝ) (ν : integers P) :
    ‖shiftedZetaCoeff P ε ν‖ ^ 2 = (ν : ℝ) ^ (-(1 + 2 * ε)) := by
  have hpos := hP.pos_of_mem_integers ν.2
  rw [norm_shiftedZetaCoeff hP, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]
  congr 1; push_cast; ring

/-- When $\sigma_c(\zeta_P) \le 1$ and $\varepsilon > 0$, the shifted zeta coefficients
$g_\varepsilon(\nu) = \nu^{-(1/2 + \varepsilon)}$ belong to $\mathcal{H}_P^2$. -/
theorem memHardyH2_shiftedZetaCoeff {P : Set ℝ} (hP : IsPrimeSet P)
    (hσ : zetaAbscissa P ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    MemHardyH2 P (shiftedZetaCoeff P ε) := by
  rw [memHardyH2_iff_summable_sq]
  have hs : zetaAbscissa P < (((1 + 2 * ε : ℝ) : ℂ).re : EReal) := by
    refine hσ.trans_lt ?_
    rw [Complex.ofReal_re, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff]
    linarith
  refine (summable_norm_integers_cpow_neg hP hs).congr fun ν ↦ ?_
  rw [norm_shiftedZetaCoeff_sq hP,
    Complex.norm_cpow_eq_rpow_re_of_pos (hP.pos_of_mem_integers ν.2), neg_re, Complex.ofReal_re]

/-- Sharpness witness for `Beurling.memHardyH2_shiftedZetaCoeff` at $\varepsilon = 0$: over
`Beurling.ordinaryPrimeSet`, `shiftedZetaCoeff ordinaryPrimeSet 0` does not belong to
$\mathcal{H}_{P_{\mathrm{ord}}}^2$. -/
theorem not_memHardyH2_shiftedZetaCoeff_ordinaryPrimeSet_zero :
    ¬ MemHardyH2 ordinaryPrimeSet (shiftedZetaCoeff ordinaryPrimeSet 0) := by
  rw [memHardyH2_iff_summable_sq]
  intro hsum
  have hseq : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 : ℝ))) :=
    (((integerOrderIsoNat isPrimeSet_ordinaryPrimeSet
      ordinaryPrimeSet_nonempty).toEquiv.summable_iff
      (f := fun ν : integers ordinaryPrimeSet ↦
        ‖shiftedZetaCoeff ordinaryPrimeSet 0 ν‖ ^ 2)).mpr hsum).congr fun n ↦ by
      simp [RelIso.coe_fn_toEquiv, norm_shiftedZetaCoeff_sq isPrimeSet_ordinaryPrimeSet]
  have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ))) :=
    (summable_nat_add_iff 1).mp (hseq.congr fun n ↦ by push_cast; rfl)
  linarith [Real.summable_nat_rpow.mp hnat]

private lemma mulConv_mul_cpow {P : Set ℝ} (hP : IsPrimeSet P) (a b : integers P → ℂ) (z : ℂ)
    (ν : integers P) :
    mulConv P (fun μ ↦ a μ * ((μ : ℝ) : ℂ) ^ z) (fun μ ↦ b μ * ((μ : ℝ) : ℂ) ^ z) ν =
      mulConv P a b ν * ((ν : ℝ) : ℂ) ^ z := by
  rw [mulConv_eq_sum hP, mulConv_eq_sum hP, Finset.sum_mul]
  refine Finset.sum_congr rfl fun uv huv ↦ ?_
  have hmul : (uv.1 : ℝ) * (uv.2 : ℝ) = (ν : ℝ) :=
    congrArg Subtype.val ((finite_mulFiber hP ν).mem_toFinset.mp huv)
  rw [← hmul, ofReal_mul_cpow_of_pos (hP.pos_of_mem_integers uv.1.2)
    (hP.pos_of_mem_integers uv.2.2) z]
  ring

private lemma summable_norm_mulConv {P : Set ℝ} (hP : IsPrimeSet P) {f g : integers P → ℂ}
    (hf : Summable (fun μ ↦ ‖f μ‖)) (hg : Summable (fun μ ↦ ‖g μ‖)) :
    Summable (fun ν ↦ ‖mulConv P f g ν‖) := by
  classical
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (c := (∑' μ, ‖f μ‖) * (∑' μ, ‖g μ‖)) fun S ↦ ?_
  let x : ℝ := ∑ μ ∈ S, (μ : ℝ)
  have hfin : {μ : integers P | (μ : ℝ) ≤ x}.Finite :=
    ((finite_integers_inter_Iic hP x).preimage Subtype.val_injective.injOn).subset
      fun μ hμ ↦ ⟨μ.2, hμ⟩
  let F : Finset (integers P) := hfin.toFinset
  have hstep1 : ∑ ν ∈ S, ‖mulConv P f g ν‖ ≤
      ∑ u ∈ F, ∑ v ∈ F, ∑ ν ∈ S, if u * v = ν then ‖f u‖ * ‖g v‖ else 0 := by
    have hcomm : (∑ ν ∈ S, ∑ u ∈ F, ∑ v ∈ F, if u * v = ν then ‖f u‖ * ‖g v‖ else 0) =
        ∑ u ∈ F, ∑ v ∈ F, ∑ ν ∈ S, if u * v = ν then ‖f u‖ * ‖g v‖ else 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [← hcomm]; refine Finset.sum_le_sum fun ν hν ↦ ?_
    have hνx : (ν : ℝ) ≤ x := Finset.single_le_sum (fun μ _ ↦ (hP.pos_of_mem_integers μ.2).le) hν
    have hfib : (finite_mulFiber hP ν).toFinset = (F ×ˢ F).filter (fun uv ↦ uv.1 * uv.2 = ν) := by
      ext uv; simp only [(finite_mulFiber hP ν).mem_toFinset, Set.mem_ofPred_eq,
        Finset.mem_filter, Finset.mem_product, F, hfin.mem_toFinset]
      refine ⟨fun hm ↦ ⟨⟨?_, ?_⟩, hm⟩, And.right⟩
      · exact (le_mul_of_one_le_right (hP.pos_of_mem_integers uv.1.2).le
          (hP.one_le_of_mem_integers uv.2.2)).trans ((congrArg Subtype.val hm).le.trans hνx)
      · exact (le_mul_of_one_le_left (hP.pos_of_mem_integers uv.2.2).le
          (hP.one_le_of_mem_integers uv.1.2)).trans ((congrArg Subtype.val hm).le.trans hνx)
    rw [mulConv_eq_sum hP, hfib, Finset.sum_filter, Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    split_ifs <;> simp
  have hstep2 : (∑ u ∈ F, ∑ v ∈ F, ∑ ν ∈ S, if u * v = ν then ‖f u‖ * ‖g v‖ else 0) ≤
      (∑ u ∈ F, ‖f u‖) * (∑ v ∈ F, ‖g v‖) := by
    rw [Finset.sum_mul_sum]; refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    by_cases huv : u * v ∈ S
    · rw [Finset.sum_eq_single (u * v)]
      · simp
      · intro _ _ hne; simp [Ne.symm hne]
      · exact fun hnot ↦ absurd huv hnot
    · rw [Finset.sum_eq_zero fun ν hν ↦ ite_eq_right fun (heq : u * v = ν) ↦ huv (heq.symm ▸ hν)]
      positivity
  exact hstep1.trans <| hstep2.trans <| mul_le_mul
    (hf.sum_le_tsum F fun _ _ ↦ norm_nonneg _) (hg.sum_le_tsum F fun _ _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)

private lemma sq_succ_le_sum_mul_succ (k : ℕ) :
    (k + 1) ^ 2 ≤ ∑ j ∈ Finset.range (k + 1), (j + 1) * (k - j + 1) := by
  have h2sum : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range (m + 1), (j + 1) = (m + 1) * (m + 2) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have h6 : 6 * ∑ j ∈ Finset.range (k + 1), (j + 1) * (k - j + 1) =
      (k + 3) * (k + 2) * (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hdiff : (∑ j ∈ Finset.range (k + 2), (j + 1) * (k + 1 - j + 1)) =
          (∑ j ∈ Finset.range (k + 1), (j + 1) * (k - j + 1)) +
            (∑ j ∈ Finset.range (k + 1), (j + 1)) + (k + 2) := by
        rw [Finset.sum_range_succ (n := k + 1), Nat.sub_self, zero_add, mul_one, ← add_assoc,
          ← Finset.sum_add_distrib]
        refine congrArg (· + (k + 2)) (Finset.sum_congr rfl fun j hj ↦ ?_)
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show k + 1 - j + 1 = (k - j + 1) + 1 by omega, mul_add, mul_one]
      have h3 := h2sum k
      linarith
  have hge : 6 * (k + 1) ^ 2 ≤ (k + 3) * (k + 2) * (k + 1) := by
    rcases k with _ | k
    · norm_num
    · have hid : (k + 1 + 3) * (k + 1 + 2) * (k + 1 + 1) =
          6 * (k + 1 + 1) ^ 2 + k * (k + 1) * (k + 2) := by ring
      omega
  omega

private noncomputable def expToIntEquiv {P : Set ℝ} (hP : IsPrimeSet P) :
    (P →₀ ℕ) ≃ integers P :=
  Multiplicative.ofAdd.trans (factorizationMulEquiv hP).toEquiv

private lemma expToIntEquiv_add {P : Set ℝ} (hP : IsPrimeSet P) (e₁ e₂ : P →₀ ℕ) :
    expToIntEquiv hP (e₁ + e₂) = expToIntEquiv hP e₁ * expToIntEquiv hP e₂ :=
  map_mul (factorizationMulEquiv hP) (Multiplicative.ofAdd e₁) (Multiplicative.ofAdd e₂)

private noncomputable def buildExp {P : Set ℝ} (s : Finset P) (f : s → ℕ) : P →₀ ℕ :=
  ∑ p : s, Finsupp.single p.1 (f p)

private lemma buildExp_apply {P : Set ℝ} [DecidableEq P] (s : Finset P) (f : s → ℕ) (q : P) :
    buildExp s f q = if hq : q ∈ s then f ⟨q, hq⟩ else 0 := by
  have hsum : ∀ u : Finset s, (∑ p ∈ u, Finsupp.single p.1 (f p)) q =
      ∑ p ∈ u, Finsupp.single p.1 (f p) q := fun u ↦ by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih,
        Finset.sum_insert ha]
  rw [buildExp, hsum Finset.univ]
  by_cases hq : q ∈ s
  · rw [dite_eq_left hq, Finset.sum_eq_single ⟨q, hq⟩]
    · simp
    · rintro ⟨r, _⟩ _ hne; exact Finsupp.single_eq_of_ne fun h ↦ hne (Subtype.ext h.symm)
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  · rw [dite_eq_right hq]
    exact Finset.sum_eq_zero fun r _ ↦ Finsupp.single_eq_of_ne fun h ↦ hq (h ▸ r.2)

private lemma buildExp_le_of_mem_piFinset {P : Set ℝ} [DecidableEq P] (e : P →₀ ℕ)
    {f : e.support → ℕ}
    (hf : f ∈ Fintype.piFinset (fun p : e.support ↦ Finset.range (e p.1 + 1))) :
    buildExp e.support f ≤ e := fun q ↦ by
  rw [buildExp_apply]; split_ifs with hq
  · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf ⟨q, hq⟩))
  · exact Nat.zero_le _

private lemma mulConv_exp_eq_sum_piFinset {P : Set ℝ} [DecidableEq P] (hP : IsPrimeSet P)
    (a b : integers P → ℂ) (e : P →₀ ℕ) :
    mulConv P a b (expToIntEquiv hP e) =
      ∑ f ∈ Fintype.piFinset (fun p : e.support ↦ Finset.range (e p.1 + 1)),
        a (expToIntEquiv hP (buildExp e.support f)) *
          b (expToIntEquiv hP (e - buildExp e.support f)) := by
  let box := Fintype.piFinset (fun p : e.support ↦ Finset.range (e p.1 + 1))
  have hfib_mem : ∀ f ∈ box,
      (expToIntEquiv hP (buildExp e.support f), expToIntEquiv hP (e - buildExp e.support f)) ∈
        (finite_mulFiber hP (expToIntEquiv hP e)).toFinset := fun f hf ↦ by
    rw [(finite_mulFiber hP _).mem_toFinset, Set.mem_ofPred_eq, ← expToIntEquiv_add,
      add_tsub_cancel_of_le (buildExp_le_of_mem_piFinset e hf)]
  rw [mulConv_eq_sum hP]
  refine (Finset.sum_bij
    (fun f _ ↦ (expToIntEquiv hP (buildExp e.support f),
      expToIntEquiv hP (e - buildExp e.support f)))
    hfib_mem ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro f₁ _ f₂ _ heq
    have hb : buildExp e.support f₁ = buildExp e.support f₂ :=
      (expToIntEquiv hP).injective (Prod.mk.inj heq).1
    funext ⟨q, hq⟩
    have hq_eq := congrArg (fun g : P →₀ ℕ ↦ g q) hb
    simpa [buildExp_apply, hq] using hq_eq
  · intro uv huv
    have hmul : uv.1 * uv.2 = expToIntEquiv hP e :=
      (finite_mulFiber hP _).mem_toFinset.mp huv
    let e₁ := (expToIntEquiv hP).symm uv.1
    let e₂ := (expToIntEquiv hP).symm uv.2
    have he_add : e₁ + e₂ = e := (expToIntEquiv hP).injective (by
      rw [expToIntEquiv_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hmul])
    let f : e.support → ℕ := fun p ↦ e₁ p.1
    have hf_box : f ∈ box := Fintype.mem_piFinset.mpr fun p ↦ Finset.mem_range.mpr <|
      Nat.lt_succ_of_le (by
        have := congrArg (fun g : P →₀ ℕ ↦ g p.1) he_add
        dsimp only [f]; simp at this; omega)
    have hbuild_e₁ : buildExp e.support f = e₁ := Finsupp.ext fun q ↦ by
      rw [buildExp_apply]; split_ifs with hq
      · rfl
      · have h0 : e q = 0 := Finsupp.notMem_support_iff.mp hq
        have := congrArg (fun g : P →₀ ℕ ↦ g q) he_add; simp [h0] at this; omega
    have he_sub : e - buildExp e.support f = e₂ := by
      rw [hbuild_e₁, ← he_add, add_tsub_cancel_left]
    exact ⟨f, hf_box, Prod.ext (by simp [hbuild_e₁, e₁]) (by simp [he_sub, e₂])⟩

private lemma mulConv_one_one_apply {P : Set ℝ} (hP : IsPrimeSet P) (e : P →₀ ℕ) :
    mulConv P 1 1 (expToIntEquiv hP e) = ((∏ p ∈ e.support, (e p + 1) : ℕ) : ℂ) := by
  classical
  rw [mulConv_exp_eq_sum_piFinset hP 1 1 e]
  simp only [Pi.one_apply, mul_one, Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset,
    Finset.card_range]
  rw [Finset.prod_coe_sort e.support (fun p ↦ e p + 1)]

private lemma norm_mulConv_one_one_sq_le_d4 {P : Set ℝ} (hP : IsPrimeSet P) (ν : integers P) :
    ‖mulConv P 1 1 ν‖ ^ 2 ≤ ‖mulConv P (mulConv P 1 1) (mulConv P 1 1) ν‖ := by
  classical
  let e : P →₀ ℕ := (expToIntEquiv hP).symm ν
  have hν : expToIntEquiv hP e = ν := (expToIntEquiv hP).apply_symm_apply ν
  rw [← hν, mulConv_one_one_apply hP e, mulConv_exp_eq_sum_piFinset hP _ _ e]
  let box := Fintype.piFinset (fun p : e.support ↦ Finset.range (e p.1 + 1))
  have hsupp_sub : ∀ d : P →₀ ℕ, d ≤ e →
      ∏ p ∈ d.support, (d p + 1) = ∏ p : e.support, (d p.1 + 1) := fun d hd ↦ by
    have hsub : d.support ⊆ e.support := fun q hq ↦
      Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hq; have := hd q; omega)
    rw [Finset.prod_subset hsub (fun q _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, zero_add]),
      Finset.prod_coe_sort e.support (fun p ↦ d p + 1)]
  have hterm : ∀ f ∈ box,
      mulConv P 1 1 (expToIntEquiv hP (buildExp e.support f)) *
        mulConv P 1 1 (expToIntEquiv hP (e - buildExp e.support f)) =
      ((∏ p : e.support, (f p + 1) * (e p.1 - f p + 1) : ℕ) : ℂ) := fun f hf ↦ by
    have hle : buildExp e.support f ≤ e := buildExp_le_of_mem_piFinset e hf
    rw [mulConv_one_one_apply hP (buildExp e.support f),
      mulConv_one_one_apply hP (e - buildExp e.support f),
      hsupp_sub (buildExp e.support f) hle,
      hsupp_sub (e - buildExp e.support f) tsub_le_self, ← Nat.cast_mul,
      ← Finset.prod_mul_distrib]
    congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp [Finsupp.tsub_apply, buildExp_apply, p.2]
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum,
    ← Finset.prod_univ_sum (fun p : e.support ↦ Finset.range (e p.1 + 1))
      (fun p j ↦ (j + 1) * (e p.1 - j + 1)),
    Complex.norm_natCast, Complex.norm_natCast, ← Nat.cast_pow]
  norm_cast
  rw [← Finset.prod_coe_sort e.support (fun p ↦ e p + 1), ← Finset.prod_pow]
  exact Finset.prod_le_prod fun p _ ↦ sq_succ_le_sum_mul_succ (e p.1)

/-- When $\sigma_c(\zeta_P) \le 1$ and $\varepsilon > 0$, the self-convolution
$g_\varepsilon \star g_\varepsilon$ of `shiftedZetaCoeff P ε` belongs to $\mathcal{H}_P^2$. -/
theorem memHardyH2_mulConv_shiftedZetaCoeff {P : Set ℝ} (hP : IsPrimeSet P)
    (hσ : zetaAbscissa P ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    MemHardyH2 P (mulConv P (shiftedZetaCoeff P ε) (shiftedZetaCoeff P ε)) := by
  rw [memHardyH2_iff_summable_sq]
  let s₂ : ℂ := ((1 + 2 * ε : ℝ) : ℂ)
  let w : integers P → ℂ := fun ν ↦ ((ν : ℝ) : ℂ) ^ (-s₂)
  have hs : zetaAbscissa P < (s₂.re : EReal) := by
    refine hσ.trans_lt ?_
    rw [Complex.ofReal_re, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
      EReal.coe_lt_coe_iff]; linarith
  have hw_sum : Summable (fun ν : integers P ↦ ‖w ν‖) := summable_norm_integers_cpow_neg hP hs
  have hw2_sum : Summable (fun ν ↦ ‖mulConv P w w ν‖) := summable_norm_mulConv hP hw_sum hw_sum
  have hw4_sum : Summable (fun ν ↦ ‖mulConv P (mulConv P w w) (mulConv P w w) ν‖) :=
    summable_norm_mulConv hP hw2_sum hw2_sum
  refine hw4_sum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun ν ↦ ?_
  have hg_eq : shiftedZetaCoeff P ε =
      fun μ ↦ (1 : integers P → ℂ) μ * ((μ : ℝ) : ℂ) ^ (-((1 / 2 + ε : ℝ) : ℂ)) := by
    ext μ; simp [shiftedZetaCoeff_def]
  have hw_eq : w = fun μ ↦ (1 : integers P → ℂ) μ * ((μ : ℝ) : ℂ) ^ (-s₂) := by
    ext μ; simp [w]
  have hw2_eq : mulConv P w w = fun μ ↦ mulConv P 1 1 μ * ((μ : ℝ) : ℂ) ^ (-s₂) := by
    ext μ; rw [hw_eq]; exact mulConv_mul_cpow hP 1 1 (-s₂) μ
  have hw4_eq : mulConv P (mulConv P w w) (mulConv P w w) ν =
      mulConv P (mulConv P 1 1) (mulConv P 1 1) ν * w ν := by
    rw [hw2_eq]; exact mulConv_mul_cpow hP (mulConv P 1 1) (mulConv P 1 1) (-s₂) ν
  have hnorm_w : ‖w ν‖ = (ν : ℝ) ^ (-(1 + 2 * ε)) := by
    simp only [w, s₂, Complex.norm_cpow_eq_rpow_re_of_pos (hP.pos_of_mem_integers ν.2),
      neg_re, Complex.ofReal_re]
  rw [hg_eq, mulConv_mul_cpow hP 1 1 _ ν, norm_mul, mul_pow, ← shiftedZetaCoeff_def,
    norm_shiftedZetaCoeff_sq hP, hw4_eq, norm_mul, hnorm_w]
  exact mul_le_mul_of_nonneg_right (norm_mulConv_one_one_sq_le_d4 hP ν) (by
    rw [← hnorm_w]; exact norm_nonneg _)

/-- When $\sigma_c(\zeta_P) \le 1$ and $\varepsilon > 0$, the shifted Möbius coefficients
$a_\varepsilon$ belong to $\mathcal{H}_P^2$. -/
theorem memHardyH2_shiftedMoebiusCoeff {P : Set ℝ} (hP : IsPrimeSet P)
    (hσ : zetaAbscissa P ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    MemHardyH2 P (shiftedMoebiusCoeff P ε) :=
  memHardyH2_iff_summable_sq.mpr <|
    (memHardyH2_iff_summable_sq.mp (memHardyH2_shiftedZetaCoeff hP hσ hε)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun ν ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_shiftedMoebiusCoeff_le P ε ν) 2

/-- When $\sigma_c(\zeta_P) \le 1$ and $\varepsilon > 0$, the self-convolution
$a_\varepsilon \star a_\varepsilon$ of `shiftedMoebiusCoeff P ε` belongs to $\mathcal{H}_P^2$. -/
theorem memHardyH2_mulConv_shiftedMoebiusCoeff {P : Set ℝ} (hP : IsPrimeSet P)
    (hσ : zetaAbscissa P ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    MemHardyH2 P (mulConv P (shiftedMoebiusCoeff P ε) (shiftedMoebiusCoeff P ε)) := by
  rw [memHardyH2_iff_summable_sq]
  refine (memHardyH2_iff_summable_sq.mp
    (memHardyH2_mulConv_shiftedZetaCoeff hP hσ hε)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun ν ↦ ?_
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [mulConv_eq_sum hP, mulConv_eq_sum hP]
  have hreal : (∑ uv ∈ (finite_mulFiber hP ν).toFinset,
      shiftedZetaCoeff P ε uv.1 * shiftedZetaCoeff P ε uv.2) =
      ((∑ uv ∈ (finite_mulFiber hP ν).toFinset,
        ‖shiftedZetaCoeff P ε uv.1‖ * ‖shiftedZetaCoeff P ε uv.2‖ : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    rw [norm_shiftedZetaCoeff hP, norm_shiftedZetaCoeff hP,
      shiftedZetaCoeff_eq_ofReal_rpow hP, shiftedZetaCoeff_eq_ofReal_rpow hP]
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun uv _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_shiftedMoebiusCoeff_le P ε uv.1)
    (norm_shiftedMoebiusCoeff_le P ε uv.2) (norm_nonneg _) (norm_nonneg _)

private lemma mulConv_moebius_one {P : Set ℝ} (hP : IsPrimeSet P) :
    mulConv P (moebius P) 1 = deltaOne P := by
  classical
  ext ν
  let e : P →₀ ℕ := (expToIntEquiv hP).symm ν
  have hν : expToIntEquiv hP e = ν := (expToIntEquiv hP).apply_symm_apply ν
  by_cases h1 : ν = 1
  · subst h1
    have hfib : (finite_mulFiber hP 1).toFinset = {(1, 1)} := by
      ext uv; simp only [(finite_mulFiber hP 1).mem_toFinset, Set.mem_ofPred_eq,
        Finset.mem_singleton]
      refine ⟨fun hm ↦ Prod.ext ?_ ?_, fun h ↦ by rw [h]; simp⟩
      · exact Subtype.ext <| le_antisymm
          ((le_mul_of_one_le_right (hP.pos_of_mem_integers uv.1.2).le
            (hP.one_le_of_mem_integers uv.2.2)).trans_eq (congrArg Subtype.val hm))
          (hP.one_le_of_mem_integers uv.1.2)
      · exact Subtype.ext <| le_antisymm
          ((le_mul_of_one_le_left (hP.pos_of_mem_integers uv.2.2).le
            (hP.one_le_of_mem_integers uv.1.2)).trans_eq (congrArg Subtype.val hm))
          (hP.one_le_of_mem_integers uv.2.2)
    rw [mulConv_eq_sum hP, hfib, Finset.sum_singleton, moebius_one hP, deltaOne_one]; simp
  · rw [deltaOne_of_ne_one h1, ← hν, mulConv_exp_eq_sum_piFinset hP (moebius P) 1 e]
    simp only [Pi.one_apply, mul_one]
    have he_ne : e ≠ 0 :=
      fun h0 ↦ h1 (by rw [← hν, h0]; exact map_one (factorizationMulEquiv hP))
    obtain ⟨p₀, hp₀⟩ := Finsupp.support_nonempty_iff.mpr he_ne
    let box := Fintype.piFinset (fun p : e.support ↦ Finset.range (e p.1 + 1))
    let sqfreeBox := Fintype.piFinset (fun _ : e.support ↦ Finset.range 2)
    have hsub : sqfreeBox ⊆ box := fun f hf ↦ Fintype.mem_piFinset.mpr fun p ↦
      Finset.mem_range.mpr <| (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf p)).trans_le <|
        Nat.succ_le_succ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp p.2))
    rw [← Finset.sum_subset hsub (fun f _ hf_not ↦ by
      rw [moebius_eq_of_isPrimeSet hP]; dsimp only
      have hsym : Multiplicative.toAdd
          ((factorizationMulEquiv hP).symm (expToIntEquiv hP (buildExp e.support f))) =
          buildExp e.support f :=
        (expToIntEquiv hP).symm_apply_apply (buildExp e.support f)
      refine ite_eq_right fun hall ↦ hf_not (Fintype.mem_piFinset.mpr fun p ↦ ?_)
      have hall' : ∀ q ∈ (buildExp e.support f).support, buildExp e.support f q ≤ 1 :=
        hsym ▸ hall
      rw [Finset.mem_range]
      by_cases hfp : f p = 0
      · omega
      · have hmem : p.1 ∈ (buildExp e.support f).support :=
          Finsupp.mem_support_iff.mpr (by simpa [buildExp_apply, p.2] using hfp)
        have hle1 := hall' p.1 hmem
        rw [buildExp_apply, dite_eq_left p.2, Subtype.eta] at hle1; omega)]
    have hterm_sq : ∀ f ∈ sqfreeBox,
        moebius P (expToIntEquiv hP (buildExp e.support f)) =
          ∏ p : e.support, ((-1 : ℂ) ^ f p) := fun f hf ↦ by
      rw [moebius_eq_of_isPrimeSet hP]; dsimp only
      have hsym : Multiplicative.toAdd
          ((factorizationMulEquiv hP).symm (expToIntEquiv hP (buildExp e.support f))) =
          buildExp e.support f :=
        (expToIntEquiv hP).symm_apply_apply (buildExp e.support f)
      have hall : ∀ q ∈ (buildExp e.support f).support, buildExp e.support f q ≤ 1 := fun q hq ↦ by
        by_cases hqe : q ∈ e.support
        · have hlt2 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hf ⟨q, hqe⟩)
          rw [buildExp_apply, dite_eq_left hqe]; omega
        · exact absurd (by simp [buildExp_apply, hqe] : buildExp e.support f q = 0)
            (Finsupp.mem_support_iff.mp hq)
      have hall' : ∀ q ∈
          (Multiplicative.toAdd ((factorizationMulEquiv hP).symm
            (expToIntEquiv hP (buildExp e.support f)))).support,
          Multiplicative.toAdd ((factorizationMulEquiv hP).symm
            (expToIntEquiv hP (buildExp e.support f))) q ≤ 1 := hsym.symm ▸ hall
      rw [ite_eq_left hall', hsym]
      have hcard : (buildExp e.support f).support.card = ∑ p : e.support, f p := by
        have hsupp_eq : (buildExp e.support f).support =
            (Finset.univ.filter (fun p : e.support ↦ f p = 1)).map
              ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext q
          rw [Finsupp.mem_support_iff, buildExp_apply, Finset.mem_map]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          split_ifs with hqe
          · have hlt2 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hf ⟨q, hqe⟩)
            refine ⟨fun hne ↦ ⟨⟨q, hqe⟩, by omega, rfl⟩, ?_⟩
            rintro ⟨p, h1, rfl⟩
            have hp_eq : (⟨p.1, hqe⟩ : e.support) = p := rfl
            rw [hp_eq, h1]; exact Nat.one_ne_zero
          · exact ⟨fun hne ↦ absurd rfl hne, fun ⟨p, _, hval⟩ ↦ absurd (hval ▸ p.2) hqe⟩
        rw [hsupp_eq, Finset.card_map, Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hlt2 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hf p)
        by_cases hp1 : f p = 1
        · simp [hp1]
        · simp [hp1]; omega
      rw [hcard, Finset.prod_pow_eq_pow_sum]
    rw [Finset.sum_congr rfl hterm_sq,
      ← Finset.prod_univ_sum (fun _ : e.support ↦ Finset.range 2) (fun _ j ↦ (-1 : ℂ) ^ j)]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨p₀, hp₀⟩) (by simp [Finset.sum_range_succ])

/-- Multiplicative convolution inverse identity $a_\varepsilon \star g_\varepsilon = \delta_1$ on
$\mathbb{N}_P$ for any Beurling prime set $P$. -/
theorem mulConv_shiftedMoebiusCoeff_shiftedZetaCoeff {P : Set ℝ} (hP : IsPrimeSet P) (ε : ℝ) :
    mulConv P (shiftedMoebiusCoeff P ε) (shiftedZetaCoeff P ε) = deltaOne P := by
  ext ν
  have ha : shiftedMoebiusCoeff P ε =
      fun μ ↦ moebius P μ * ((μ : ℝ) : ℂ) ^ (-((1 / 2 + ε : ℝ) : ℂ)) :=
    funext (shiftedMoebiusCoeff_def P ε)
  have hg : shiftedZetaCoeff P ε =
      fun μ ↦ (1 : integers P → ℂ) μ * ((μ : ℝ) : ℂ) ^ (-((1 / 2 + ε : ℝ) : ℂ)) := by
    ext μ; simp [shiftedZetaCoeff_def]
  rw [ha, hg, mulConv_mul_cpow hP (moebius P) 1 _ ν, mulConv_moebius_one hP,
    ← shiftedZetaCoeff_def]
  by_cases h1 : ν = 1
  · subst h1; simp
  · rw [deltaOne_of_ne_one h1, zero_mul]

/-- For any Beurling prime set $P$ with $\sigma_c(\zeta_P) \le 1$ and any $\varepsilon > 0$,
`shiftedMoebiusCoeff P ε` is outer in $\mathcal{H}_P^2$. -/
theorem isOuter_shiftedMoebiusCoeff {P : Set ℝ} (hP : IsPrimeSet P)
    (hσ : zetaAbscissa P ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    IsOuter hP (shiftedMoebiusCoeff P ε) := by
  have hnorm_eq : (fun ν : integers P ↦ (‖shiftedZetaCoeff P ε ν‖ : ℂ)) = shiftedZetaCoeff P ε := by
    ext ν; rw [norm_shiftedZetaCoeff hP, shiftedZetaCoeff_eq_ofReal_rpow hP]
  exact isOuter_of_mulConv_eq_deltaOne hP
    (memHardyH2_shiftedMoebiusCoeff hP hσ hε)
    (memHardyH2_mulConv_shiftedMoebiusCoeff hP hσ hε)
    (memHardyH2_shiftedZetaCoeff hP hσ hε)
    (mulConv_shiftedMoebiusCoeff_shiftedZetaCoeff hP ε)
    (hnorm_eq.symm ▸ memHardyH2_mulConv_shiftedZetaCoeff hP hσ hε)

/-- Concrete unconditional witness on `Beurling.ordinaryPrimeSet`: for every $\varepsilon > 0$,
`shiftedMoebiusCoeff ordinaryPrimeSet ε` is outer in $\mathcal{H}_{P_{\mathrm{ord}}}^2$. -/
theorem isOuter_shiftedMoebiusCoeff_ordinaryPrimeSet {ε : ℝ} (hε : 0 < ε) :
    IsOuter isPrimeSet_ordinaryPrimeSet (shiftedMoebiusCoeff ordinaryPrimeSet ε) :=
  isOuter_shiftedMoebiusCoeff isPrimeSet_ordinaryPrimeSet
    zetaAbscissa_ordinaryPrimeSet.le hε

/-! ### 2. Zero-Order Reciprocal Zeta Convergence and Counterexample to Helson's Conjecture -/

private lemma convex_re_gt_ereal (x : EReal) : Convex ℝ {s : ℂ | x < (s.re : EReal)} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
  have hmin : min z₁.re z₂.re ≤ (a • z₁ + b • z₂).re := by
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    calc min z₁.re z₂.re
        = a * min z₁.re z₂.re + b * min z₁.re z₂.re := by rw [← add_mul, hab, one_mul]
      _ ≤ a * z₁.re + b * z₂.re := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  exact (lt_min hz₁ hz₂).trans_le (EReal.coe_le_coe_iff.mpr hmin)

private lemma genAbscissaConv_moebius_le_one {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    (hσ : zetaAbscissa P ≤ 1) :
    genAbscissaConv (zetaFreqSeq hP hne) (seqCoeff hP hne (moebius P)) ≤ 1 := by
  refine genAbscissaConv_le_of_forall_lt fun y hy ↦ ?_
  have hs : zetaAbscissa P < (((y : ℝ) : ℂ).re : EReal) := hσ.trans_lt (by simpa using hy)
  have hcoeff : (fun n ↦ moebius P (integerOrderIsoNat hP hne n)) =
      seqCoeff hP hne (moebius P) :=
    funext fun n ↦ (seqCoeff_def hP hne (moebius P) n).symm
  exact (hcoeff ▸ genDirichletAbsConverges_moebius hP hne hs).converges

private lemma eq_genDirichletSum_moebius_on_max {P : Set ℝ} (hP : IsPrimeSet P)
    (hne : P.Nonempty) (hσ : zetaAbscissa P ≤ 1) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hG_eq : ∀ s : ℂ, 1 < s.re → G s = (zeta P s)⁻¹) :
    ∀ s : ℂ, max (genAbscissaConv (zetaFreqSeq hP hne) (seqCoeff hP hne (moebius P)))
        ((1 / 2 : ℝ) : EReal) < s.re →
      G s = genDirichletSum (zetaFreqSeq hP hne) (seqCoeff hP hne (moebius P)) s := by
  let lam := zetaFreqSeq hP hne
  let a_μ := seqCoeff hP hne (moebius P)
  have hadm := isAdmissibleFreqSeq_zetaFreqSeq hP hne
  have habsc_le1 : genAbscissaConv lam a_μ ≤ 1 := genAbscissaConv_moebius_le_one hP hne hσ
  let x₀ : EReal := max (genAbscissaConv lam a_μ) ((1 / 2 : ℝ) : EReal)
  let U : Set ℂ := {s : ℂ | x₀ < (s.re : EReal)}
  have hU_open : IsOpen U := isOpen_lt continuous_const
    (EReal.continuous_coe_iff.mpr continuous_id |>.comp Complex.continuous_re)
  have hsub_G : U ⊆ {s : ℂ | 1 / 2 < s.re} := fun _ hs ↦
    EReal.coe_lt_coe_iff.mp ((le_max_right _ _).trans_lt hs)
  have hsub_D : U ⊆ {s : ℂ | genAbscissaConv lam a_μ < s.re} := fun _ (hs : x₀ < _) ↦
    (le_max_left _ _).trans_lt hs
  have hG_an : AnalyticOnNhd ℂ G U := (hG_diff.mono hsub_G).analyticOnNhd hU_open
  have hD_an : AnalyticOnNhd ℂ (genDirichletSum lam a_μ) U :=
    ((differentiableOn_genDirichletSum hadm.monotone a_μ).mono hsub_D).analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by
    simp only [U, x₀, Set.mem_ofPred_eq, Complex.re_ofNat]
    exact max_lt (habsc_le1.trans_lt (EReal.coe_lt_coe_iff.mpr one_lt_two))
      (EReal.coe_lt_coe_iff.mpr (by norm_num))
  have hev : G =ᶠ[𝓝 (2 : ℂ)] genDirichletSum lam a_μ := by
    have hnhds : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hnhds] with s hs
    have hcoeff : (fun n ↦ moebius P (integerOrderIsoNat hP hne n)) = a_μ :=
      funext fun n ↦ (seqCoeff_def hP hne (moebius P) n).symm
    rw [hG_eq s hs, ← hcoeff,
      ← genDirichletSum_moebius hP hne (hσ.trans_lt (EReal.coe_lt_coe_iff.mpr hs))]
  intro s hs
  exact hG_an.eqOn_of_preconnected_of_eventuallyEq hD_an (convex_re_gt_ereal x₀).isPreconnected
    h2_mem hev hs

/-- For a Bohr-spaced Beurling prime sequence $q$ with $\sigma_c(\zeta_q) \le 1$, if
$\zeta_q(s)^{-1}$ admits a holomorphic continuation $G$ to $\{\mathrm{Re}(s) > 1/2\}$ of zero
polynomial vertical growth order, then the ordered Beurling Möbius Dirichlet series converges at
every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1/2$. -/
theorem genDirichletConverges_moebius_of_zeroOrder {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hbohr : SatisfiesBohrCondition (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩))
    (hσ : zetaAbscissa (Set.range q) ≤ 1) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hG_eq : ∀ s : ℂ, 1 < s.re → G s = (zeta (Set.range q) s)⁻¹)
    (hG_grow : ∀ θ₀ : ℝ, 1 / 2 < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    GenDirichletConverges (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)
      (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ (moebius (Set.range q))) s := by
  let hP := hq.isPrimeSet_range
  let hne : (Set.range q).Nonempty := ⟨q 0, Set.mem_range_self 0⟩
  have hconv_top : genAbscissaConv (zetaFreqSeq hP hne)
      (seqCoeff hP hne (moebius (Set.range q))) < ⊤ :=
    (genAbscissaConv_moebius_le_one hP hne hσ).trans_lt (EReal.coe_lt_top (1 : ℝ))
  exact genDirichletConverges_of_zeroOrder (isAdmissibleFreqSeq_zetaFreqSeq hP hne) hbohr
    hconv_top hG_diff (eq_genDirichletSum_moebius_on_max hP hne hσ hG_diff hG_eq) hG_grow hs

/-- For a Bohr-spaced Beurling prime sequence $q$ with $\sigma_c(\zeta_q) \le 1$, if
$\zeta_q(s)^{-1}$ admits a holomorphic continuation $G$ to $\{\mathrm{Re}(s) > 1/2\}$ of zero
polynomial vertical growth order, then the ordered Beurling Möbius Dirichlet sum equals $G(s)$ on
$\{\mathrm{Re}(s) > 1/2\}$. -/
theorem genDirichletSum_moebius_eq_of_zeroOrder {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hbohr : SatisfiesBohrCondition (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩))
    (hσ : zetaAbscissa (Set.range q) ≤ 1) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hG_eq : ∀ s : ℂ, 1 < s.re → G s = (zeta (Set.range q) s)⁻¹)
    (hG_grow : ∀ θ₀ : ℝ, 1 / 2 < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    genDirichletSum (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)
      (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ (moebius (Set.range q))) s =
        G s := by
  let hP := hq.isPrimeSet_range
  let hne : (Set.range q).Nonempty := ⟨q 0, Set.mem_range_self 0⟩
  have hconv_top : genAbscissaConv (zetaFreqSeq hP hne)
      (seqCoeff hP hne (moebius (Set.range q))) < ⊤ :=
    (genAbscissaConv_moebius_le_one hP hne hσ).trans_lt (EReal.coe_lt_top (1 : ℝ))
  exact genDirichletSum_eq_of_zeroOrder (isAdmissibleFreqSeq_zetaFreqSeq hP hne) hbohr
    hconv_top hG_diff (eq_genDirichletSum_moebius_on_max hP hne hσ hG_diff hG_eq) hG_grow hs

/-- Abscissa bound $\sigma_c(\mu_q) \le 1/2$ for the Beurling Möbius Dirichlet series under
Bohr's gap condition and zero-order reciprocal zeta continuation to $\{\mathrm{Re}(s) > 1/2\}$. -/
theorem genAbscissaConv_moebius_le_half_of_zeroOrder {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hbohr : SatisfiesBohrCondition (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩))
    (hσ : zetaAbscissa (Set.range q) ≤ 1) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hG_eq : ∀ s : ℂ, 1 < s.re → G s = (zeta (Set.range q) s)⁻¹)
    (hG_grow : ∀ θ₀ : ℝ, 1 / 2 < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α) :
    genAbscissaConv (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)
      (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ (moebius (Set.range q))) ≤
        ((1 / 2 : ℝ) : EReal) :=
  genAbscissaConv_le_of_forall_lt fun y hy ↦
    genDirichletConverges_moebius_of_zeroOrder hq hbohr hσ hG_diff hG_eq hG_grow
      (by simpa using EReal.coe_lt_coe_iff.mp hy)

/-- From a holomorphic representation $\zeta_P(s) = s e^{Z(s)} / (s - 1)$ on
$\{\mathrm{Re}(s) > 1\}$ with $Z$ holomorphic on $\{\mathrm{Re}(s) > 1/2\}$ and
$\lVert Z(\sigma + i t) \rVert \le C \sqrt{\log(|t| + 2)}$, the reciprocal
$G(s) = (s - 1) e^{-Z(s)} / s$ satisfies zero-order vertical growth on $\{\mathrm{Re}(s) > 1/2\}$
and $G(1) = 0$. -/
theorem exists_recipZeta_zeroOrder_of_expZ {P : Set ℝ} {Z : ℂ → ℂ}
    (hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re})
    (hZ_eq : ∀ s : ℂ, 1 < s.re → zeta P s = s * Complex.exp (Z s) / (s - 1))
    (hZ_grow : ∀ σ₀ : ℝ, 1 / 2 < σ₀ → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ,
        ‖Z ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.sqrt (Real.log (|t| + 2))) :
    ∃ G : ℂ → ℂ, G 1 = 0 ∧ DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → G s = (zeta P s)⁻¹) ∧
      ∀ θ₀ : ℝ, 1 / 2 < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
        ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α := by
  refine ⟨fun s ↦ (s - 1) * Complex.exp (-Z s) / s, by simp, ?_, ?_, ?_⟩
  · exact ((differentiableOn_id.sub (differentiableOn_const 1)).mul
      hZ_diff.neg.cexp).div differentiableOn_id fun s hs ↦
      Complex.ne_zero_of_re_pos (by simp only [Set.mem_ofPred_eq] at hs; linarith)
  · intro s hs
    dsimp only
    have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hs1 : s - 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re (sub_eq_zero.mp h); simp at this; linarith
    rw [hZ_eq s hs, inv_div, Complex.exp_neg]; field_simp [hs0, hs1, Complex.exp_ne_zero (Z s)]
  · intro θ₀ hθ₀ α hα
    obtain ⟨C_Z, hCZ_pos, hCZ⟩ := hZ_grow θ₀ hθ₀
    refine ⟨3 * Real.exp (C_Z ^ 2 / α) * 2 ^ α, by positivity, fun σ hσ t ↦ ?_⟩
    dsimp only
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs_re : 1 / 2 < s.re := by
      have hre : s.re = σ := by simp [s]
      linarith
    have hs_norm : 1 / 2 < ‖s‖ := hs_re.trans_le (Complex.re_le_norm s)
    have hrat : ‖(s - 1) / s‖ ≤ 3 := by
      rw [sub_div, div_self (Complex.ne_zero_of_re_pos (by linarith)), one_div]
      refine (norm_sub_le 1 s⁻¹).trans ?_
      rw [norm_one, norm_inv]
      have : ‖s‖⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
      linarith
    have hL_pos : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith [abs_nonneg t])
    have hu_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have hquad : C_Z * Real.sqrt (Real.log (|t| + 2)) ≤
        C_Z ^ 2 / α + α * Real.log (|t| + 2) := by
      have hsq_nn : 0 ≤ (C_Z / Real.sqrt α - Real.sqrt α * Real.sqrt (Real.log (|t| + 2))) ^ 2 :=
        sq_nonneg _
      have hexp_sq : (C_Z / Real.sqrt α - Real.sqrt α * Real.sqrt (Real.log (|t| + 2))) ^ 2 =
          C_Z ^ 2 / α - 2 * (C_Z * Real.sqrt (Real.log (|t| + 2))) +
            α * Real.log (|t| + 2) := by
        rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hL_pos.le]
        have hcancel : 2 * (C_Z / Real.sqrt α) * (Real.sqrt α * Real.sqrt (Real.log (|t| + 2))) =
            2 * (C_Z * Real.sqrt (Real.log (|t| + 2))) := by field_simp [hu_pos.ne']
        rw [hcancel]
      have hpos1 : 0 ≤ C_Z ^ 2 / α := by positivity
      have hpos2 : 0 ≤ α * Real.log (|t| + 2) := by positivity
      linarith
    have hexp_le : ‖Complex.exp (-Z s)‖ ≤
        Real.exp (C_Z ^ 2 / α) * 2 ^ α * (1 + |t|) ^ α := by
      rw [Complex.norm_exp]
      have hre_le : (-Z s).re ≤ C_Z ^ 2 / α + α * Real.log (|t| + 2) :=
        (Complex.re_le_norm (-Z s)).trans ((norm_neg (Z s)).le.trans
          ((hCZ σ hσ t).trans hquad))
      calc Real.exp (-Z s).re
          ≤ Real.exp (C_Z ^ 2 / α + α * Real.log (|t| + 2)) := Real.exp_le_exp.mpr hre_le
        _ = Real.exp (C_Z ^ 2 / α) * (|t| + 2) ^ α := by
            rw [Real.exp_add, Real.rpow_def_of_pos (by linarith [abs_nonneg t]), mul_comm α]
        _ ≤ Real.exp (C_Z ^ 2 / α) * (2 * (1 + |t|)) ^ α :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) hα.le)
              (Real.exp_nonneg _)
        _ = Real.exp (C_Z ^ 2 / α) * 2 ^ α * (1 + |t|) ^ α := by
            rw [Real.mul_rpow zero_le_two (by positivity), mul_assoc]
    calc ‖(s - 1) * Complex.exp (-Z s) / s‖
        = ‖(s - 1) / s‖ * ‖Complex.exp (-Z s)‖ := by rw [mul_div_right_comm, norm_mul]
      _ ≤ 3 * (Real.exp (C_Z ^ 2 / α) * 2 ^ α * (1 + |t|) ^ α) :=
          mul_le_mul hrat hexp_le (norm_nonneg _) (by positivity)
      _ = 3 * Real.exp (C_Z ^ 2 / α) * 2 ^ α * (1 + |t|) ^ α := by ring

private lemma genDirichletPartialSum_shiftedMoebiusCoeff {P : Set ℝ} (hP : IsPrimeSet P)
    (hne : P.Nonempty) (ε : ℝ) (s : ℂ) (N : ℕ) :
    genDirichletPartialSum (zetaFreqSeq hP hne) (seqCoeff hP hne (shiftedMoebiusCoeff P ε)) s N =
      genDirichletPartialSum (zetaFreqSeq hP hne) (seqCoeff hP hne (moebius P))
        (s + ((1 / 2 + ε : ℝ) : ℂ)) N := by
  rw [genDirichletPartialSum_def, genDirichletPartialSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [genDirichletTerm_add, genDirichletTerm_def, genDirichletTerm_def, seqCoeff_def, seqCoeff_def,
    shiftedMoebiusCoeff_def, coe_integerOrderIsoNat_apply, zetaFreqSeq_def,
    ofReal_pos_cpow_eq_cexp (integerSeq_pos hP hne n), mul_assoc, mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2; ring

private lemma tendsto_partialSum_shiftedMoebiusCoeff_of_zeroOrder {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hbohr : SatisfiesBohrCondition
      (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩))
    (hσ : zetaAbscissa (Set.range q) ≤ 1) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hG_eq : ∀ s : ℂ, 1 < s.re → G s = (zeta (Set.range q) s)⁻¹)
    (hG_grow : ∀ θ₀ : ℝ, 1 / 2 < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α)
    {ε : ℝ} {s : ℂ} (hs : -ε < s.re) :
    Tendsto (genDirichletPartialSum
      (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)
      (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
        (shiftedMoebiusCoeff (Set.range q) ε)) s)
      atTop (nhds (G (s + ((1 / 2 + ε : ℝ) : ℂ)))) := by
  have hs' : 1 / 2 < (s + ((1 / 2 + ε : ℝ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hconv := genDirichletConverges_moebius_of_zeroOrder hq hbohr hσ hG_diff hG_eq hG_grow hs'
  have hsum := genDirichletSum_moebius_eq_of_zeroOrder hq hbohr hσ hG_diff hG_eq hG_grow hs'
  rw [funext (genDirichletPartialSum_shiftedMoebiusCoeff hq.isPrimeSet_range
    ⟨q 0, Set.mem_range_self 0⟩ ε s), ← hsum]
  exact hconv.tendsto_genDirichletPartialSum

/-- Under Bohr's condition and zero-order continuation $G$ of $\zeta_q(s)^{-1}$ to
$\{\mathrm{Re}(s) > 1/2\}$, the shifted Möbius generalized Dirichlet series for parameter
$\varepsilon \in \mathbb{R}$ converges at every $s \in \mathbb{C}$ with $\mathrm{Re}(s) >
-\varepsilon$. -/
theorem genDirichletConverges_shiftedMoebiusCoeff_of_zeroOrder {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hbohr : SatisfiesBohrCondition
      (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩))
    (hσ : zetaAbscissa (Set.range q) ≤ 1) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hG_eq : ∀ s : ℂ, 1 < s.re → G s = (zeta (Set.range q) s)⁻¹)
    (hG_grow : ∀ θ₀ : ℝ, 1 / 2 < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α)
    {ε : ℝ} {s : ℂ} (hs : -ε < s.re) :
    GenDirichletConverges
      (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)
      (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
        (shiftedMoebiusCoeff (Set.range q) ε)) s :=
  (genDirichletConverges_def _ _ _).mpr
    ⟨_, tendsto_partialSum_shiftedMoebiusCoeff_of_zeroOrder hq hbohr hσ hG_diff hG_eq hG_grow hs⟩

/-- Under Bohr's condition and zero-order continuation $G$ of $\zeta_q(s)^{-1}$ to
$\{\mathrm{Re}(s) > 1/2\}$, the shifted Möbius generalized Dirichlet sum evaluates to
$G(s + 1/2 + \varepsilon)$ for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > -\varepsilon$. -/
theorem genDirichletSum_shiftedMoebiusCoeff_eq_of_zeroOrder {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hbohr : SatisfiesBohrCondition
      (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩))
    (hσ : zetaAbscissa (Set.range q) ≤ 1) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hG_eq : ∀ s : ℂ, 1 < s.re → G s = (zeta (Set.range q) s)⁻¹)
    (hG_grow : ∀ θ₀ : ℝ, 1 / 2 < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α)
    {ε : ℝ} {s : ℂ} (hs : -ε < s.re) :
    genDirichletSum
      (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)
      (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
        (shiftedMoebiusCoeff (Set.range q) ε)) s = G (s + ((1 / 2 + ε : ℝ) : ℂ)) :=
  genDirichletSum_eq_of_tendsto
    (tendsto_partialSum_shiftedMoebiusCoeff_of_zeroOrder hq hbohr hσ hG_diff hG_eq hG_grow hs)

/-- Under Bohr's condition and zero-order continuation $G$ of $\zeta_q(s)^{-1}$ to
$\{\mathrm{Re}(s) > 1/2\}$, the convergence abscissa of `shiftedMoebiusCoeff (Set.range q) ε`
satisfies $\sigma_c \le -\varepsilon$. -/
theorem genAbscissaConv_shiftedMoebiusCoeff_le_of_zeroOrder {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hbohr : SatisfiesBohrCondition
      (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩))
    (hσ : zetaAbscissa (Set.range q) ≤ 1) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hG_eq : ∀ s : ℂ, 1 < s.re → G s = (zeta (Set.range q) s)⁻¹)
    (hG_grow : ∀ θ₀ : ℝ, 1 / 2 < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α)
    (ε : ℝ) :
    genAbscissaConv
      (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)
      (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
        (shiftedMoebiusCoeff (Set.range q) ε)) ≤ ((-ε : ℝ) : EReal) :=
  genAbscissaConv_le_of_forall_lt fun y hy ↦
    genDirichletConverges_shiftedMoebiusCoeff_of_zeroOrder hq hbohr hσ hG_diff hG_eq hG_grow
      (by simpa using EReal.coe_lt_coe_iff.mp hy)

/-- For a Bohr-spaced Beurling prime sequence $q$ with $\sigma_c(\zeta_q) \le 1$ whose reciprocal
zeta function extends to a zero-order holomorphic function $G$ on $\{\mathrm{Re}(s) > 1/2\}$ with
$G(1) = 0$, for every $\varepsilon \in (0, 1/2)$ the shifted Möbius coefficients
`shiftedMoebiusCoeff (Set.range q) ε` are outer in $\mathcal{H}_q^2$, have generalized Dirichlet
abscissa at most $-\varepsilon$, converge throughout $\{\mathrm{Re}(s) > 0\}$, and sum to $0$ at
$s = 1/2 - \varepsilon \in \{\mathrm{Re}(s) > 0\}$. -/
theorem isOuter_and_genDirichletSum_shiftedMoebiusCoeff_eq_zero_of_zeroOrder
    {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hbohr : SatisfiesBohrCondition (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩))
    (hσ : zetaAbscissa (Set.range q) ≤ 1) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hG_eq : ∀ s : ℂ, 1 < s.re → G s = (zeta (Set.range q) s)⁻¹) (hG_zero : G 1 = 0)
    (hG_grow : ∀ θ₀ : ℝ, 1 / 2 < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    IsOuter hq.isPrimeSet_range (shiftedMoebiusCoeff (Set.range q) ε) ∧
      genAbscissaConv (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)
        (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
          (shiftedMoebiusCoeff (Set.range q) ε)) ≤ ((-ε : ℝ) : EReal) ∧
      (∀ s : ℂ, 0 < s.re → GenDirichletConverges
        (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)
        (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
          (shiftedMoebiusCoeff (Set.range q) ε)) s) ∧
      0 < (((1 / 2 - ε : ℝ) : ℂ)).re ∧
      genDirichletSum (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)
        (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
          (shiftedMoebiusCoeff (Set.range q) ε)) ((1 / 2 - ε : ℝ) : ℂ) = 0 := by
  refine ⟨isOuter_shiftedMoebiusCoeff hq.isPrimeSet_range hσ hε0,
    genAbscissaConv_shiftedMoebiusCoeff_le_of_zeroOrder hq hbohr hσ hG_diff hG_eq hG_grow ε,
    fun s hs ↦ genDirichletConverges_shiftedMoebiusCoeff_of_zeroOrder hq hbohr hσ hG_diff hG_eq
      hG_grow (by linarith),
    by simp only [Complex.ofReal_re]; linarith, ?_⟩
  rw [genDirichletSum_shiftedMoebiusCoeff_eq_of_zeroOrder hq hbohr hσ hG_diff hG_eq hG_grow
      (by simp only [Complex.ofReal_re]; linarith),
    show ((1 / 2 - ε : ℝ) : ℂ) + ((1 / 2 + ε : ℝ) : ℂ) = 1 by push_cast; ring, hG_zero]

/-- For a Bohr-spaced Beurling prime sequence $q$ with $\sigma_c(\zeta_q) \le 1$ and holomorphic
representation $\zeta_q(s) = s e^{Z(s)} / (s - 1)$ on $\{\mathrm{Re}(s) > 1\}$ satisfying
$\lVert Z(\sigma + i t) \rVert \le C \sqrt{\log(|t| + 2)}$ on closed sub-half-planes of
$\{\mathrm{Re}(s) > 1/2\}$, for every $\varepsilon \in (0, 1/2)$ the shifted Möbius coefficients
`shiftedMoebiusCoeff (Set.range q) ε` are outer in $\mathcal{H}_q^2$, have generalized Dirichlet
abscissa at most $-\varepsilon$, converge throughout $\{\mathrm{Re}(s) > 0\}$, and sum to $0$ at
$s = 1/2 - \varepsilon \in \{\mathrm{Re}(s) > 0\}$. -/
theorem isOuter_and_genDirichletSum_shiftedMoebiusCoeff_eq_zero_of_expZ
    {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hbohr : SatisfiesBohrCondition (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩))
    (hσ : zetaAbscissa (Set.range q) ≤ 1) {Z : ℂ → ℂ}
    (hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re})
    (hZ_eq : ∀ s : ℂ, 1 < s.re → zeta (Set.range q) s = s * Complex.exp (Z s) / (s - 1))
    (hZ_grow : ∀ σ₀ : ℝ, 1 / 2 < σ₀ → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ, ‖Z ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.sqrt (Real.log (|t| + 2)))
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    IsOuter hq.isPrimeSet_range (shiftedMoebiusCoeff (Set.range q) ε) ∧
      genAbscissaConv (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)
        (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
          (shiftedMoebiusCoeff (Set.range q) ε)) ≤ ((-ε : ℝ) : EReal) ∧
      (∀ s : ℂ, 0 < s.re → GenDirichletConverges
        (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)
        (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
          (shiftedMoebiusCoeff (Set.range q) ε)) s) ∧
      0 < (((1 / 2 - ε : ℝ) : ℂ)).re ∧
      genDirichletSum (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)
        (seqCoeff hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩
          (shiftedMoebiusCoeff (Set.range q) ε)) ((1 / 2 - ε : ℝ) : ℂ) = 0 := by
  obtain ⟨G, hG0, hG_diff, hG_eq, hG_grow⟩ :=
    exists_recipZeta_zeroOrder_of_expZ hZ_diff hZ_eq hZ_grow
  exact isOuter_and_genDirichletSum_shiftedMoebiusCoeff_eq_zero_of_zeroOrder hq hbohr hσ
    hG_diff hG_eq hG0 hG_grow hε0 hε

/-- Refutation of `Beurling.HelsonPropertyFor` for a Bohr-spaced Beurling prime sequence $q$ with
$\sigma_c(\zeta_q) \le 1$ admitting a zero-order holomorphic reciprocal zeta continuation $G$ to
$\{\mathrm{Re}(s) > 1/2\}$ with $G(1) = 0$. -/
theorem not_helsonPropertyFor_of_zeroOrder {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hbohr : SatisfiesBohrCondition (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩))
    (hσ : zetaAbscissa (Set.range q) ≤ 1) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hG_eq : ∀ s : ℂ, 1 < s.re → G s = (zeta (Set.range q) s)⁻¹) (hG_zero : G 1 = 0)
    (hG_grow : ∀ θ₀ : ℝ, 1 / 2 < θ₀ → ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, θ₀ ≤ σ → ∀ t : ℝ, ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ α) :
    ¬ HelsonPropertyFor hq := by
  intro hhelson
  let hP := hq.isPrimeSet_range
  let hne : (Set.range q).Nonempty := ⟨q 0, Set.mem_range_self 0⟩
  obtain ⟨ha_outer, habsc, -, -, hzero⟩ :=
    isOuter_and_genDirichletSum_shiftedMoebiusCoeff_eq_zero_of_zeroOrder hq hbohr hσ
      hG_diff hG_eq hG_zero hG_grow (ε := 1 / 4) (by norm_num) (by norm_num)
  let s₀ : ℂ := ((1 / 2 - (1 / 4 : ℝ) : ℝ) : ℂ)
  have hs₀_gt : genAbscissaConv (fun n ↦ Real.log (integerSeq hP hne n))
      (seqCoeff hP hne (shiftedMoebiusCoeff (Set.range q) (1 / 4))) < (s₀.re : EReal) := by
    rw [← funext (zetaFreqSeq_def hP hne)]
    exact habsc.trans_lt (by simp only [s₀, Complex.ofReal_re, EReal.coe_lt_coe_iff]; norm_num)
  have hne_zero := hhelson.genDirichletSum_ne_zero_of_trivialChar ha_outer hs₀_gt
  rw [← funext (zetaFreqSeq_def hP hne)] at hne_zero
  exact hne_zero hzero

/-- Refutation of `Beurling.HelsonPropertyFor` for a Bohr-spaced Beurling prime sequence $q$ with
$\sigma_c(\zeta_q) \le 1$ and holomorphic representation $\zeta_q(s) = s e^{Z(s)} / (s - 1)$ on
$\{\mathrm{Re}(s) > 1\}$ satisfying $\lVert Z(\sigma + i t) \rVert \le C \sqrt{\log(|t| + 2)}$ on
closed sub-half-planes of $\{\mathrm{Re}(s) > 1/2\}$. -/
theorem not_helsonPropertyFor_of_expZ {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hbohr : SatisfiesBohrCondition (zetaFreqSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩))
    (hσ : zetaAbscissa (Set.range q) ≤ 1) {Z : ℂ → ℂ}
    (hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re})
    (hZ_eq : ∀ s : ℂ, 1 < s.re → zeta (Set.range q) s = s * Complex.exp (Z s) / (s - 1))
    (hZ_grow : ∀ σ₀ : ℝ, 1 / 2 < σ₀ → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ, ‖Z ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.sqrt (Real.log (|t| + 2))) :
    ¬ HelsonPropertyFor hq := by
  obtain ⟨G, hG0, hG_diff, hG_eq, hG_grow⟩ :=
    exists_recipZeta_zeroOrder_of_expZ hZ_diff hZ_eq hZ_grow
  exact not_helsonPropertyFor_of_zeroOrder hq hbohr hσ hG_diff hG_eq hG0 hG_grow

end Papers.arxiv_2301_11782
