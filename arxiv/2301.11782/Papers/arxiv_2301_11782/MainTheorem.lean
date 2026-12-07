module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Broucke, Athanasios Kouroupis,
   Karl-Mikael Perfekt, "A note on Bohr's theorem for Beurling integer systems",
   arXiv:2301.11782 (v3), https://arxiv.org/abs/2301.11782v3, DOI:
   https://doi.org/10.1007/s00208-023-02756-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11782.HardyCounterexample
public import Papers.arxiv_2301_11782.PerronDensity
public import Papers.arxiv_2301_11782.RandomExpSum
public import Papers.arxiv_2301_11782.RandomGap
public import Papers.arxiv_2301_11782.ZetaContinuation

/-!
# Bohr--Riemann--Lindelöf Beurling Primes and Refutation of Helson's Conjecture

This module unifies the probabilistic gap estimates, exponential-sum concentration, analytic
continuation, Gaussian-smoothed Perron density inversion, and Hardy-space reciprocal-zeta
construction from Broucke--Kouroupis--Perfekt (`arXiv:2301.11782v3`, `D12.tex`) to establish:

* **Almost-sure pruned random Beurling systems** (`ae_exists_pruned_primeSeq_bohr_rh_lh`): under
  `Measure.infinitePi liNodeMeasure`, for every $A > 1$, almost surely there exist a finite index
  set $S \subseteq \mathbb{N}$ and a Beurling prime sequence $q$ enumerating
  $\mathrm{range}(\omega) \setminus \omega(S)$ that simultaneously satisfies
  $\sigma_c(\zeta_q) \le 1$, Bohr's condition on `Beurling.zetaFreqSeq`, the pairwise Diophantine
  gap $\lvert \nu - \mu \rvert \ge (\nu \mu)^{-A}$, the holomorphic representation
  $\zeta_q(s) = s e^{Z(s)} / (s - 1)$ on $\{\mathrm{Re}(s) > 1\}$ with
  $\lVert Z(\sigma + i t) \rVert \ll_{\sigma_0} \sqrt{\log(|t| + 2)}$ on closed half-planes in
  $\{\mathrm{Re}(s) > 1/2\}$, zero-free analytic continuation to
  $\{\mathrm{Re}(s) > 1/2\} \setminus \{1\}$ with a simple pole at $s = 1$, prime counting
  $\pi_q(x) = \mathrm{modLi}(x) + O(1)$, and integer counting
  $N_q(x) = a x + O_\varepsilon(x^{1/2 + \varepsilon})$ for some $a > 0$ and all $\varepsilon > 0$.
* **Existence of a Bohr--Riemann--Lindelöf Beurling prime system**: both the strengthened
  parametric form retaining the $Z(s)$ representation, $\sigma_c(\zeta_q) \le 1$, and pairwise
  power-law gap (`exists_isPrimeSeq_bohr_rh_lh_of_pairwise_gap`) and the crisp five-part
  existential statement (`exists_isPrimeSeq_bohr_rh_lh`).
* **Reciprocal zeta convergence, full outer counterexample family, and refutation of Helson's
  conjecture**: combining the $A = 2$ Beurling prime system with the shifted Möbius Hardy-space
  counterexample yields a single Bohr--Riemann--Lindelöf Beurling prime sequence $q$ for which the
  reciprocal zeta series $1 / \zeta_q$ converges throughout $\{\mathrm{Re}(s) > 1/2\}$ and every
  shifted Möbius series $f_\varepsilon(s) = 1 / \zeta_q(s + 1/2 + \varepsilon)$ ($0 < \varepsilon <
  1/2$) is outer in $\mathcal{H}_q^2$, converges on $\{\mathrm{Re}(s) > 0\}$, and vanishes at
  $s = 1/2 - \varepsilon$ (`exists_isPrimeSeq_bohr_rh_lh_recipZeta_and_outer_family`,
  `exists_outer_and_genDirichletSum_eq_zero`), unconditionally disproving
  `Beurling.HelsonConjecture` (`not_helsonConjecture`).

## Main declarations

- `Papers.arxiv_2301_11782.ae_exists_pruned_primeSeq_bohr_rh_lh`
- `Papers.arxiv_2301_11782.exists_isPrimeSeq_bohr_rh_lh_of_pairwise_gap`
- `Papers.arxiv_2301_11782.exists_isPrimeSeq_bohr_rh_lh`
- `Papers.arxiv_2301_11782.exists_isPrimeSeq_bohr_rh_lh_recipZeta_and_outer_family`
- `Papers.arxiv_2301_11782.exists_outer_and_genDirichletSum_eq_zero`
- `Papers.arxiv_2301_11782.not_helsonConjecture`

## Source correspondence

- `D12.tex`, `\label{th: Bohr+RH+LH}` parts `(i)`--`(v)`
  (`\label{analc}`,
  lines 131--147) and proof properties `(a)`--`(b)` (`\label{Z(s)}`, lines 302--310, 365--367):
  `Papers.arxiv_2301_11782.ae_exists_pruned_primeSeq_bohr_rh_lh`,
  `Papers.arxiv_2301_11782.exists_isPrimeSeq_bohr_rh_lh_of_pairwise_gap`,
  `Papers.arxiv_2301_11782.exists_isPrimeSeq_bohr_rh_lh`.
- `D12.tex`, Section 1 lines 169--173 (`\eqref{eq:fdef}`) and
  Section 3 lines 419--439 (unnumbered reciprocal-zeta convergence proposition and unconditional
  refutation of Helson's conjecture):
  `Papers.arxiv_2301_11782.exists_isPrimeSeq_bohr_rh_lh_recipZeta_and_outer_family`,
  `Papers.arxiv_2301_11782.exists_outer_and_genDirichletSum_eq_zero`,
  `Papers.arxiv_2301_11782.not_helsonConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11782

open PaperLib.Beurling Complex Filter Finset MeasureTheory Set
open scoped Topology

/-! ### 1. Almost-Sure Pruned Random Beurling Systems -/

/-- Almost surely under `Measure.infinitePi liNodeMeasure`, for every exponent $A > 1$
there exist a finite index set $S \subseteq \mathbb{N}$ and a Beurling prime sequence $q$
enumerating $\mathrm{range}(\omega) \setminus \omega(S)$ that satisfies $\sigma_c(\zeta_q) \le 1$,
Bohr's gap condition, the pairwise Diophantine separation $\lvert \nu - \mu \rvert \ge
(\nu \mu)^{-A}$, the holomorphic representation $\zeta_q(s) = s e^{Z(s)} / (s - 1)$ on
$\{\mathrm{Re}(s) > 1\}$ with $\lVert Z(\sigma + i t) \rVert \ll_{\sigma_0}
\sqrt{\log(|t| + 2)}$ on closed half-planes in $\{\mathrm{Re}(s) > 1/2\}$, zero-free analytic
continuation to $\{\mathrm{Re}(s) > 1/2\} \setminus \{1\}$ with a simple pole at $s = 1$,
prime-counting asymptotic $\pi_q(x) = \mathrm{modLi}(x) + O(1)$, and integer-counting asymptotic
$N_q(x) = a x + O_\varepsilon(x^{1/2 + \varepsilon})$ for some $a > 0$ and all $\varepsilon > 0$. -/
theorem ae_exists_pruned_primeSeq_bohr_rh_lh {A : ℝ} (hA : 1 < A) :
    ∀ᵐ ω ∂Measure.infinitePi liNodeMeasure,
      ∃ (S : Finset ℕ) (q : ℕ → ℝ) (hq : IsPrimeSeq q),
        Set.range q = Set.range ω \ ω '' (S : Set ℕ) ∧
        zetaAbscissa (Set.range q) ≤ 1 ∧
        SatisfiesBohrCondition
          (zetaFreqSeq hq.isPrimeSet_range (Set.range_nonempty q)) ∧
        (∀ ν μ : integers (Set.range q), (ν : ℝ) ≠ (μ : ℝ) →
          ((ν : ℝ) * (μ : ℝ)) ^ (-A) ≤ |(ν : ℝ) - (μ : ℝ)|) ∧
        (∃ Z : ℂ → ℂ,
          DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re} ∧
          (∀ s : ℂ, 1 < s.re → zeta (Set.range q) s = s * Complex.exp (Z s) / (s - 1)) ∧
          (∀ σ₀ : ℝ, 1 / 2 < σ₀ → ∃ C > (0 : ℝ),
            ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ,
              ‖Z ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.sqrt (Real.log (|t| + 2))) ∧
          DifferentiableOn ℂ (fun s : ℂ ↦ s * Complex.exp (Z s) / (s - 1))
            ({s : ℂ | 1 / 2 < s.re} \ {1}) ∧
          (∀ s ∈ ({s : ℂ | 1 / 2 < s.re} \ {1} : Set ℂ),
            s * Complex.exp (Z s) / (s - 1) ≠ 0) ∧
          Tendsto (fun s : ℂ ↦ (s - 1) * (s * Complex.exp (Z s) / (s - 1)))
            (𝓝[≠] 1) (𝓝 (Complex.exp (Z 1))) ∧
          Complex.exp (Z 1) ≠ 0) ∧
        (fun x : ℝ ↦ (primeCounting (Set.range q) x : ℝ) - modLi x) =O[atTop]
          (fun _ : ℝ ↦ (1 : ℝ)) ∧
        (∃ a > (0 : ℝ), ∀ ε : ℝ, 0 < ε →
          (fun x : ℝ ↦ (integerCounting (Set.range q) x : ℝ) - a * x) =O[atTop]
            (fun x : ℝ ↦ x ^ (1 / 2 + ε))) := by
  filter_upwards [ae_isPrimeSeq_infinitePi, ae_mem_Ioo_liNode_infinitePi,
    ae_eventually_notMem_badGapEvent_infinitePi hA, ae_expSum_bound_infinitePi]
    with ω hω hIoo hev hExp
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  let S : Finset ℕ := Finset.range K
  let P : Set ℝ := Set.range ω \ ω '' (S : Set ℕ)
  have hP : IsPrimeSet P := isPrimeSet_range_sdiff_image hω S
  have hP_inf : P.Infinite := infinite_range_sdiff_image hω S
  obtain ⟨q, ⟨hq, hq_range⟩, -⟩ := hP.exists_unique_isPrimeSeq hP_inf
  have hlow : ∀ n : ℕ, liNode (n + 1) ≤ ω n := fun n ↦ (hIoo n).1.le
  have hnot : ∀ k : ℕ, k ∉ S → ω ∉ badGapEvent A k := fun k hk ↦
    hK k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
  have hgapP : ∀ ν μ : integers P, (ν : ℝ) ≠ (μ : ℝ) →
      ((ν : ℝ) * (μ : ℝ)) ^ (-A) ≤ |(ν : ℝ) - (μ : ℝ)| :=
    pairwise_gap_of_sdiff_finset (by linarith) hω hlow hnot
  have hgap : ∀ ν μ : integers (Set.range q), (ν : ℝ) ≠ (μ : ℝ) →
      ((ν : ℝ) * (μ : ℝ)) ^ (-A) ≤ |(ν : ℝ) - (μ : ℝ)| := by
    intro ν μ hne
    exact hgapP ⟨ν.1, hq_range ▸ ν.2⟩ ⟨μ.1, hq_range ▸ μ.2⟩ hne
  have hbohr : SatisfiesBohrCondition
      (zetaFreqSeq hq.isPrimeSet_range (Set.range_nonempty q)) :=
    satisfiesBohrCondition_of_pairwise_rpow_gap hq.isPrimeSet_range (Set.range_nonempty q) hgap
  obtain ⟨Z₀, hZ₀_diff, hZ₀_eq, hZ₀_grow⟩ := exists_zeta_expZ_of_expSum_bound hω hIoo hExp
  obtain ⟨hσP, Z, hZ_diff, hZ_eqP, hZ_grow⟩ :=
    exists_zeta_sdiff_expZ_of_expZ hω hlow S hZ₀_diff hZ₀_eq hZ₀_grow
  have hσ : zetaAbscissa (Set.range q) ≤ 1 := hq_range.symm ▸ hσP
  have hZ_eq : ∀ s : ℂ, 1 < s.re → zeta (Set.range q) s = s * Complex.exp (Z s) / (s - 1) := by
    simpa only [hq_range] using hZ_eqP
  obtain ⟨hF_diff, -, hF_ne, hF_pole, hres_ne⟩ :=
    analyticExtension_properties_of_expZ hZ_diff hZ_eq
  have hpi : (fun x : ℝ ↦ (primeCounting (Set.range q) x : ℝ) - modLi x) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [hq_range] using primeCounting_sdiff_isBigO_one hIoo S
  have hN := integerCounting_isBigO_of_expZ hq.isPrimeSet_range hσ hZ_diff hZ_eq hZ_grow
  exact ⟨S, q, hq, hq_range, hσ, hbohr, hgap,
    ⟨Z, hZ_diff, hZ_eq, hZ_grow, hF_diff, hF_ne, hF_pole, hres_ne⟩, hpi, hN⟩

/-! ### 2. Bohr--Riemann--Lindelöf Beurling Prime Systems -/

/-- For every exponent $A > 1$, there exists a Beurling prime sequence $q$ with
$\sigma_c(\zeta_q) \le 1$, pairwise Diophantine separation $\lvert \nu - \mu \rvert \ge
(\nu \mu)^{-A}$ among distinct Beurling integers, Bohr's frequency-gap condition, a holomorphic
representation $\zeta_q(s) = s e^{Z(s)} / (s - 1)$ on $\{\mathrm{Re}(s) > 1\}$ with
$\lVert Z(\sigma + i t) \rVert \ll_{\sigma_0} \sqrt{\log(|t| + 2)}$ on every closed half-plane
$\{\mathrm{Re}(s) \ge \sigma_0\}$ ($\sigma_0 > 1/2$), zero-free analytic continuation to
$\{\mathrm{Re}(s) > 1/2\} \setminus \{1\}$ with a simple pole at $s = 1$, prime counting
$\pi_q(x) = \mathrm{modLi}(x) + O(1)$, and integer counting
$N_q(x) = a x + O_\varepsilon(x^{1/2 + \varepsilon})$ for some $a > 0$ and all $\varepsilon > 0$. -/
theorem exists_isPrimeSeq_bohr_rh_lh_of_pairwise_gap {A : ℝ} (hA : 1 < A) :
    ∃ (q : ℕ → ℝ) (hq : IsPrimeSeq q) (Z : ℂ → ℂ),
      zetaAbscissa (Set.range q) ≤ 1 ∧
      SatisfiesBohrCondition
        (zetaFreqSeq hq.isPrimeSet_range (Set.range_nonempty q)) ∧
      (∀ ν μ : integers (Set.range q), (ν : ℝ) ≠ (μ : ℝ) →
        ((ν : ℝ) * (μ : ℝ)) ^ (-A) ≤ |(ν : ℝ) - (μ : ℝ)|) ∧
      DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → zeta (Set.range q) s = s * Complex.exp (Z s) / (s - 1)) ∧
      (∀ σ₀ : ℝ, 1 / 2 < σ₀ → ∃ C > (0 : ℝ),
        ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ,
          ‖Z ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.sqrt (Real.log (|t| + 2))) ∧
      DifferentiableOn ℂ (fun s : ℂ ↦ s * Complex.exp (Z s) / (s - 1))
        ({s : ℂ | 1 / 2 < s.re} \ {1}) ∧
      (∀ s ∈ ({s : ℂ | 1 / 2 < s.re} \ {1} : Set ℂ),
        s * Complex.exp (Z s) / (s - 1) ≠ 0) ∧
      Tendsto (fun s : ℂ ↦ (s - 1) * (s * Complex.exp (Z s) / (s - 1)))
        (𝓝[≠] 1) (𝓝 (Complex.exp (Z 1))) ∧
      Complex.exp (Z 1) ≠ 0 ∧
      (fun x : ℝ ↦ (primeCounting (Set.range q) x : ℝ) - modLi x) =O[atTop]
        (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (∃ a > (0 : ℝ), ∀ ε : ℝ, 0 < ε →
        (fun x : ℝ ↦ (integerCounting (Set.range q) x : ℝ) - a * x) =O[atTop]
          (fun x : ℝ ↦ x ^ (1 / 2 + ε))) := by
  obtain ⟨ω, S, q, hq, -, hσ, hbohr, hgap,
    ⟨Z, hZ_diff, hZ_eq, hZ_grow, hF_diff, hF_ne, hF_pole, hres_ne⟩, hpi, hN⟩ :=
    (ae_exists_pruned_primeSeq_bohr_rh_lh hA).exists
  exact ⟨q, hq, Z, hσ, hbohr, hgap, hZ_diff, hZ_eq, hZ_grow, hF_diff, hF_ne, hF_pole, hres_ne,
    hpi, hN⟩

/-- Existence of a Beurling prime sequence satisfying the analytic continuation, zero-free
half-plane $\{\mathrm{Re}(s) > 1/2\}$, prime-counting error $\pi_q(x) = \mathrm{modLi}(x) + O(1)$,
integer-counting density $N_q(x) = a x + O_\varepsilon(x^{1/2 + \varepsilon})$ for some $a > 0$
and all $\varepsilon > 0$, and Bohr's frequency-gap condition. -/
theorem exists_isPrimeSeq_bohr_rh_lh :
    ∃ (q : ℕ → ℝ) (hq : IsPrimeSeq q) (F : ℂ → ℂ),
      DifferentiableOn ℂ F ({s : ℂ | 1 / 2 < s.re} \ {1}) ∧
      (∀ s : ℂ, 1 < s.re → F s = zeta (Set.range q) s) ∧
      (∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun s : ℂ ↦ (s - 1) * F s) (𝓝[≠] 1) (𝓝 L)) ∧
      (∀ s ∈ ({s : ℂ | 1 / 2 < s.re} \ {1} : Set ℂ), F s ≠ 0) ∧
      (fun x : ℝ ↦ (primeCounting (Set.range q) x : ℝ) - modLi x) =O[atTop]
        (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (∃ a > (0 : ℝ), ∀ ε : ℝ, 0 < ε →
        (fun x : ℝ ↦ (integerCounting (Set.range q) x : ℝ) - a * x) =O[atTop]
          (fun x : ℝ ↦ x ^ (1 / 2 + ε))) ∧
      SatisfiesBohrCondition
        (zetaFreqSeq hq.isPrimeSet_range (Set.range_nonempty q)) := by
  obtain ⟨q, hq, Z, -, hbohr, -, -, hZ_eq, -, hF_diff, hF_ne, hF_pole, hres_ne, hpi, hN⟩ :=
    exists_isPrimeSeq_bohr_rh_lh_of_pairwise_gap (A := 2) (by norm_num)
  exact ⟨q, hq, fun s ↦ s * Complex.exp (Z s) / (s - 1), hF_diff,
    fun s hs ↦ (hZ_eq s hs).symm, ⟨Complex.exp (Z 1), hres_ne, hF_pole⟩, hF_ne, hpi, hN, hbohr⟩

/-! ### 3. Reciprocal Zeta Convergence and Unconditional Refutation of Helson's Conjecture -/

/-- Unconditional Section 3 instantiation of Theorem 1.3 together with the unnumbered reciprocal
zeta convergence proposition and the full counterexample family `\eqref{eq:fdef}`: there exists a
Beurling prime sequence $q$ satisfying all five properties of Theorem 1.3 (and
$\sigma_c(\zeta_q) \le 1$) such that the ordered Beurling Möbius Dirichlet series $1 / \zeta_q$
converges throughout $\{\mathrm{Re}(s) > 1/2\}$ (with convergence abscissa $\le 1/2$), and for
every $\varepsilon \in (0, 1/2)$, the shifted Möbius series
$f_\varepsilon(s) = 1 / \zeta_q(s + 1/2 + \varepsilon)$ is outer in $\mathcal{H}_q^2$, has
convergence abscissa $\le -\varepsilon$, converges throughout $\{\mathrm{Re}(s) > 0\}$, and
vanishes at $s = 1/2 - \varepsilon \in \{\mathrm{Re}(s) > 0\}$. -/
theorem exists_isPrimeSeq_bohr_rh_lh_recipZeta_and_outer_family :
    ∃ (q : ℕ → ℝ) (hq : IsPrimeSeq q) (F : ℂ → ℂ),
      zetaAbscissa (Set.range q) ≤ 1 ∧
      DifferentiableOn ℂ F ({s : ℂ | 1 / 2 < s.re} \ {1}) ∧
      (∀ s : ℂ, 1 < s.re → F s = zeta (Set.range q) s) ∧
      (∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun s : ℂ ↦ (s - 1) * F s) (𝓝[≠] 1) (𝓝 L)) ∧
      (∀ s ∈ ({s : ℂ | 1 / 2 < s.re} \ {1} : Set ℂ), F s ≠ 0) ∧
      (fun x : ℝ ↦ (primeCounting (Set.range q) x : ℝ) - modLi x) =O[atTop]
        (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (∃ a > (0 : ℝ), ∀ ε : ℝ, 0 < ε →
        (fun x : ℝ ↦ (integerCounting (Set.range q) x : ℝ) - a * x) =O[atTop]
          (fun x : ℝ ↦ x ^ (1 / 2 + ε))) ∧
      SatisfiesBohrCondition
        (zetaFreqSeq hq.isPrimeSet_range (Set.range_nonempty q)) ∧
      (∀ s : ℂ, 1 / 2 < s.re →
        GenDirichletConverges (zetaFreqSeq hq.isPrimeSet_range (Set.range_nonempty q))
          (seqCoeff hq.isPrimeSet_range (Set.range_nonempty q) (moebius (Set.range q))) s) ∧
      genAbscissaConv (zetaFreqSeq hq.isPrimeSet_range (Set.range_nonempty q))
        (seqCoeff hq.isPrimeSet_range (Set.range_nonempty q) (moebius (Set.range q))) ≤
          ((1 / 2 : ℝ) : EReal) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        IsOuter hq.isPrimeSet_range (shiftedMoebiusCoeff (Set.range q) ε) ∧
        genAbscissaConv (zetaFreqSeq hq.isPrimeSet_range (Set.range_nonempty q))
          (seqCoeff hq.isPrimeSet_range (Set.range_nonempty q)
            (shiftedMoebiusCoeff (Set.range q) ε)) ≤ ((-ε : ℝ) : EReal) ∧
        (∀ s : ℂ, 0 < s.re → GenDirichletConverges
          (zetaFreqSeq hq.isPrimeSet_range (Set.range_nonempty q))
          (seqCoeff hq.isPrimeSet_range (Set.range_nonempty q)
            (shiftedMoebiusCoeff (Set.range q) ε)) s) ∧
        0 < (((1 / 2 - ε : ℝ) : ℂ)).re ∧
        genDirichletSum (zetaFreqSeq hq.isPrimeSet_range (Set.range_nonempty q))
          (seqCoeff hq.isPrimeSet_range (Set.range_nonempty q)
            (shiftedMoebiusCoeff (Set.range q) ε)) ((1 / 2 - ε : ℝ) : ℂ) = 0) := by
  obtain ⟨q, hq, Z, hσ, hbohr, -, hZ_diff, hZ_eq, hZ_grow, hF_diff, hF_ne, hF_pole, hres_ne,
    hpi, hN⟩ := exists_isPrimeSeq_bohr_rh_lh_of_pairwise_gap (A := 2) (by norm_num)
  obtain ⟨G, -, hG_diff, hG_eq, hG_grow⟩ :=
    exists_recipZeta_zeroOrder_of_expZ hZ_diff hZ_eq hZ_grow
  exact ⟨q, hq, fun s ↦ s * Complex.exp (Z s) / (s - 1), hσ, hF_diff,
    fun s hs ↦ (hZ_eq s hs).symm, ⟨Complex.exp (Z 1), hres_ne, hF_pole⟩, hF_ne, hpi, hN, hbohr,
    fun _ hs ↦ genDirichletConverges_moebius_of_zeroOrder hq hbohr hσ hG_diff hG_eq hG_grow hs,
    genAbscissaConv_moebius_le_half_of_zeroOrder hq hbohr hσ hG_diff hG_eq hG_grow,
    fun _ hε0 hε ↦ isOuter_and_genDirichletSum_shiftedMoebiusCoeff_eq_zero_of_expZ hq hbohr hσ
      hZ_diff hZ_eq hZ_grow hε0 hε⟩

/-- Unconditional existence of a Bohr-spaced Beurling prime sequence $q$ and an outer element
$a \in \mathcal{H}_q^2$ whose generalized Dirichlet series converges at a point $s_0$ in its open
half-plane of convergence and vanishes at $s_0$. -/
theorem exists_outer_and_genDirichletSum_eq_zero :
    ∃ (q : ℕ → ℝ) (hq : IsPrimeSeq q) (a : integers (Set.range q) → ℂ) (s₀ : ℂ),
      SatisfiesBohrCondition
        (zetaFreqSeq hq.isPrimeSet_range (Set.range_nonempty q)) ∧
      IsOuter hq.isPrimeSet_range a ∧
      genAbscissaConv (zetaFreqSeq hq.isPrimeSet_range (Set.range_nonempty q))
        (seqCoeff hq.isPrimeSet_range (Set.range_nonempty q) a) < s₀.re ∧
      genDirichletSum (zetaFreqSeq hq.isPrimeSet_range (Set.range_nonempty q))
        (seqCoeff hq.isPrimeSet_range (Set.range_nonempty q) a) s₀ = 0 := by
  obtain ⟨q, hq, Z, hσ, hbohr, -, hZ_diff, hZ_eq, hZ_grow, -, -, -, -, -, -⟩ :=
    exists_isPrimeSeq_bohr_rh_lh_of_pairwise_gap (A := 2) (by norm_num)
  obtain ⟨ha_outer, habsc, -, -, hzero⟩ :=
    isOuter_and_genDirichletSum_shiftedMoebiusCoeff_eq_zero_of_expZ hq hbohr hσ hZ_diff hZ_eq
      hZ_grow (ε := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨q, hq, shiftedMoebiusCoeff (Set.range q) (1 / 4), ((1 / 2 - (1 / 4 : ℝ) : ℝ) : ℂ),
    hbohr, ha_outer, ?_, hzero⟩
  exact habsc.trans_lt (by simp only [Complex.ofReal_re, EReal.coe_lt_coe_iff]; norm_num)

/-- **Unconditional disproof of Helson's conjecture for Beurling systems**: there exists a
Bohr-spaced Beurling prime sequence $q$ admitting an outer element of $\mathcal{H}_q^2$ whose
generalized Dirichlet series vanishes in its half-plane of convergence. -/
theorem not_helsonConjecture : ¬ HelsonConjecture := by
  intro hhelson
  obtain ⟨q, hq, Z, hσ, hbohr, -, hZ_diff, hZ_eq, hZ_grow, -, -, -, -, -, -⟩ :=
    exists_isPrimeSeq_bohr_rh_lh_of_pairwise_gap (A := 2) (by norm_num)
  have hbohr_log : SatisfiesBohrCondition
      (fun n ↦ Real.log (integerSeq hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩ n)) := by
    rwa [← funext (zetaFreqSeq_def hq.isPrimeSet_range ⟨q 0, Set.mem_range_self 0⟩)]
  exact not_helsonPropertyFor_of_expZ hq hbohr hσ hZ_diff hZ_eq hZ_grow
    (hhelson.helsonPropertyFor hq hbohr_log)

end Papers.arxiv_2301_11782
