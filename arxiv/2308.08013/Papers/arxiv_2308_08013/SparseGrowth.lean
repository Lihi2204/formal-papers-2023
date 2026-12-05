module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronnie Pavlov, "Minimal zero entropy
   subshifts can be unrestricted along any sparse set", arXiv:2308.08013,
   https://arxiv.org/abs/2308.08013, DOI: https://doi.org/10.1017/etds.2024.42. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08013.Sharpness
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Baire.LocallyCompactRegular
import Papers.arxiv_2308_08013.BlockConcatenation
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Sparse Gap-Growth Regimes, Quasilinear Separation, and Boundary Witnesses

This module formalizes the introductory gap-growth comparison, concrete sparse sequence regimes,
positive density of $\mu^{-1}(\{1\})$, and boundary counterexamples from Section 1 of
Ronnie Pavlov, *Minimal zero entropy subshifts can be unrestricted along any sparse set*
(`psarnakv4.tex`):

1. **Pavlov Gap-Growth Hierarchy**: unshifted `IsStrictPavlovGapGrowth` ($w_{n+1} < (w_{n+1} -
   w_n)^{d+1}$ for strictly increasing $w : \mathbb{N} \to \mathbb{N}_+$) and tail-shifted
   `IsPavlovGapGrowth`, shift equivalence, gap divergence $w_{n+1} - w_n \to +\infty$, vanishing
   upper Banach density $d_{\mathbb{N}}^*(w(\mathbb{N})) = 0$, and minimal zero-entropy subshift
   subsumption.
2. **Polynomial Dichotomy & Degree-$1$ Counterexample**: polynomials $P \in \mathbb{N}[X]$ with
   $\deg P \ge 2$ satisfy `IsPavlovGapGrowth`, whereas degree-$1$ polynomials ($\deg P = 1$) are
   strictly increasing yet fail `IsPavlovGapGrowth d` for all $d \in \mathbb{N}$ and have positive
   upper Banach density $1 / P.\mathrm{coeff}\,1 > 0$.
3. **Fractional-Power & Quasilinear Separation (`natFloorRpow`, `natFloorMulLog`)**: for $\beta > 1$
   (including $\beta = 101 / 100$, $\lfloor n^{1.01} \rfloor$), $\lfloor n^\beta \rfloor$ satisfies
   `IsPavlovGapGrowth` and has zero upper Banach density; $\lfloor n \ln n \rfloor$ has zero upper
   Banach density yet fails `IsPavlovGapGrowth d` for all $d \in \mathbb{N}$; both admit minimal
   zero-entropy subshifts over $\mathrm{Fin}\,3$ with Möbius correlation limit $6 / \pi^2$.
4. **Positive Density of $\mu^{-1}(\{1\})$ & Mixing/Distality Obstruction**: squarefree parity
   decomposition yields eventually $\frac{0.5 \, |\mu^{-1}(\{1\}) \cap [1, N]|}{N} \ge
   \frac{1}{2 \pi^2}$; Baire category on $X \times X$ refutes simultaneous topological mixing and
   distality on nontrivial compact metric spaces and on `UnitAddTorus (Fin (2 * d + 4))`.

## Main declarations

- `IsStrictPavlovGapGrowth`, `IsPavlovGapGrowth`, `isPavlovGapGrowth_iff_exists_shift`,
  `tendsto_sub_atTop_of_isPavlovGapGrowth`,
  `upperBanachDensityNat_range_eq_zero_of_isPavlovGapGrowth`,
  `exists_minimal_zeroEntropy_subshift_moebius_of_isPavlovGapGrowth`.
- `exists_isStrictPavlovGapGrowth_eval_succ_of_two_le_degree`,
  `exists_isPavlovGapGrowth_eval_of_two_le_degree`, `strictMono_eval_of_degree_eq_one`,
  `not_isPavlovGapGrowth_eval_of_degree_eq_one`,
  `upperBanachDensityNat_range_eval_eq_inv_of_degree_eq_one`,
  `coverEntropy_ne_zero_of_unrestricted_eval_of_degree_eq_one`.
- `natFloorRpow`, `strictMono_natFloorRpow`, `tendsto_natFloorRpow_succ_sub_atTop`,
  `upperBanachDensityNat_range_natFloorRpow_eq_zero`, `exists_isPavlovGapGrowth_natFloorRpow`,
  `exists_minimal_zeroEntropy_subshift_moebius_natFloorRpow_six_div_pi_sq`,
  `exists_minimal_zeroEntropy_subshift_moebius_natFloorRpow_101_div_100`.
- `natFloorMulLog`, `strictMonoOn_natFloorMulLog`, `tendsto_natFloorMulLog_succ_sub_atTop`,
  `upperBanachDensityNat_range_natFloorMulLog_eq_zero`, `not_isPavlovGapGrowth_natFloorMulLog`,
  `exists_minimal_zeroEntropy_subshift_moebius_natFloorMulLog_six_div_pi_sq`.
- `eventually_le_half_card_moebius_eq_one_div`, `not_tendsto_half_card_moebius_eq_one_div_zero`.
- `exists_ne_proximal_of_isTopologicallyMixing`, `not_isDistal_nat_of_isTopologicallyMixing`,
  `not_isDistal_int_of_isTopologicallyMixing`,
  `not_exists_continuous_mixing_and_distal_unitAddTorus`,
  `not_exists_homeomorph_mixing_and_distal_unitAddTorus`.

## Source correspondence

`psarnakv4.tex`, Section 1:
- Theorem 3 (lines 82–84) vs. Theorem 5 (lines 98–106):
  `IsStrictPavlovGapGrowth`, `IsPavlovGapGrowth`, `isPavlovGapGrowth_iff_exists_shift`,
  `tendsto_sub_atTop_of_isPavlovGapGrowth`,
  `upperBanachDensityNat_range_eq_zero_of_isPavlovGapGrowth`,
  `exists_minimal_zeroEntropy_subshift_moebius_of_isPavlovGapGrowth`.
- Line 98 polynomial dichotomy & degree-$1$ counterexample:
  `exists_isPavlovGapGrowth_eval_of_two_le_degree`,
  `not_isPavlovGapGrowth_eval_of_degree_eq_one`,
  `upperBanachDensityNat_range_eval_eq_inv_of_degree_eq_one`,
  `coverEntropy_ne_zero_of_unrestricted_eval_of_degree_eq_one`.
- Lines 99–103 ($\mu^{-1}(\{1\})$, $\lfloor n^{1.01} \rfloor$, $\lfloor n \ln n \rfloor$):
  `eventually_le_half_card_moebius_eq_one_div`, `not_tendsto_half_card_moebius_eq_one_div_zero`,
  `natFloorRpow`, `exists_isPavlovGapGrowth_natFloorRpow`,
  `exists_minimal_zeroEntropy_subshift_moebius_natFloorRpow_101_div_100`, `natFloorMulLog`,
  `not_isPavlovGapGrowth_natFloorMulLog`,
  `exists_minimal_zeroEntropy_subshift_moebius_natFloorMulLog_six_div_pi_sq`.
- Line 83 vs. Remark 4(1) (line 92) mixing/distality obstruction:
  `exists_ne_proximal_of_isTopologicallyMixing`, `not_isDistal_nat_of_isTopologicallyMixing`,
  `not_forall_ne_exists_pos_forall_le_dist_of_isTopologicallyMixing`,
  `not_isDistal_int_of_isTopologicallyMixing`,
  `not_exists_continuous_mixing_and_distal_unitAddTorus`,
  `not_exists_homeomorph_mixing_and_distal_unitAddTorus`.
-/

@[expose] public section

open Filter Function Set SymbolicDynamics.FullShift
open scoped Finset Topology

namespace Papers.arxiv_2308_08013

/-! ### 1. Pavlov Thesis Gap-Growth Hierarchy -/

/-- Unshifted polynomial gap-growth condition of order $d \in \mathbb{N}$ on $w : \mathbb{N} \to
\mathbb{N}$: $w$ is strictly increasing, positive everywhere, and eventually satisfies
$w(n + 1) < (w(n + 1) - w(n))^{d + 1}$. -/
def IsStrictPavlovGapGrowth (d : ℕ) (w : ℕ → ℕ) : Prop :=
  StrictMono w ∧ (∀ n : ℕ, 0 < w n) ∧ ∀ᶠ n : ℕ in atTop, w (n + 1) < (w (n + 1) - w n) ^ (d + 1)

/-- Definitional unfolding of `Papers.arxiv_2308_08013.IsStrictPavlovGapGrowth`. -/
theorem isStrictPavlovGapGrowth_def (d : ℕ) (w : ℕ → ℕ) :
    IsStrictPavlovGapGrowth d w =
      (StrictMono w ∧ (∀ n : ℕ, 0 < w n) ∧
        ∀ᶠ n : ℕ in atTop, w (n + 1) < (w (n + 1) - w n) ^ (d + 1)) := rfl

@[simp, grind =]
theorem isStrictPavlovGapGrowth_iff {d : ℕ} {w : ℕ → ℕ} :
    IsStrictPavlovGapGrowth d w ↔
      StrictMono w ∧ (∀ n : ℕ, 0 < w n) ∧
        ∀ᶠ n : ℕ in atTop, w (n + 1) < (w (n + 1) - w n) ^ (d + 1) := Iff.rfl

/-- Tail-shifted polynomial gap-growth condition of order $d \in \mathbb{N}$ on $w : \mathbb{N} \to
\mathbb{N}$: $w$ is strictly increasing on some ray $[M, \infty)$ and eventually satisfies
$0 < w(n)$ and $w(n + 1) < (w(n + 1) - w(n))^{d + 1}$. -/
def IsPavlovGapGrowth (d : ℕ) (w : ℕ → ℕ) : Prop :=
  (∃ M : ℕ, StrictMonoOn w (Set.Ici M)) ∧
    ∀ᶠ n : ℕ in atTop, 0 < w n ∧ w (n + 1) < (w (n + 1) - w n) ^ (d + 1)

/-- Definitional unfolding of `Papers.arxiv_2308_08013.IsPavlovGapGrowth`. -/
theorem isPavlovGapGrowth_def (d : ℕ) (w : ℕ → ℕ) :
    IsPavlovGapGrowth d w =
      ((∃ M : ℕ, StrictMonoOn w (Set.Ici M)) ∧
        ∀ᶠ n : ℕ in atTop, 0 < w n ∧ w (n + 1) < (w (n + 1) - w n) ^ (d + 1)) := rfl

@[simp, grind =]
theorem isPavlovGapGrowth_iff {d : ℕ} {w : ℕ → ℕ} :
    IsPavlovGapGrowth d w ↔
      (∃ M : ℕ, StrictMonoOn w (Set.Ici M)) ∧
        ∀ᶠ n : ℕ in atTop, 0 < w n ∧ w (n + 1) < (w (n + 1) - w n) ^ (d + 1) := Iff.rfl

/-- Every sequence satisfying `IsStrictPavlovGapGrowth d w` satisfies `IsPavlovGapGrowth d w`. -/
theorem IsStrictPavlovGapGrowth.isPavlovGapGrowth {d : ℕ} {w : ℕ → ℕ}
    (hw : IsStrictPavlovGapGrowth d w) : IsPavlovGapGrowth d w :=
  ⟨⟨0, hw.1.strictMonoOn _⟩, hw.2.2.mono fun n hn ↦ ⟨hw.2.1 n, hn⟩⟩

/-- Monotonicity of `IsStrictPavlovGapGrowth` in the order parameter $d$. -/
theorem IsStrictPavlovGapGrowth.mono {d₁ d₂ : ℕ} {w : ℕ → ℕ} (hd : d₁ ≤ d₂)
    (hw : IsStrictPavlovGapGrowth d₁ w) : IsStrictPavlovGapGrowth d₂ w := by
  refine ⟨hw.1, hw.2.1, hw.2.2.mono fun n hn ↦ ?_⟩
  have hlt : w n < w (n + 1) := hw.1 (Nat.lt_succ_self n)
  exact hn.trans_le (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hd 1))

/-- Monotonicity of `IsPavlovGapGrowth` in the order parameter $d$. -/
theorem IsPavlovGapGrowth.mono {d₁ d₂ : ℕ} {w : ℕ → ℕ} (hd : d₁ ≤ d₂)
    (hw : IsPavlovGapGrowth d₁ w) : IsPavlovGapGrowth d₂ w := by
  refine ⟨hw.1, hw.2.mono fun n ⟨hpos, hn⟩ ↦ ⟨hpos, ?_⟩⟩
  have hgap : 1 ≤ w (n + 1) - w n := by
    by_contra h0
    rw [show w (n + 1) - w n = 0 by omega, zero_pow (Nat.succ_ne_zero d₁)] at hn; omega
  exact hn.trans_le (Nat.pow_le_pow_right hgap (Nat.add_le_add_right hd 1))

/-- `IsPavlovGapGrowth d w` holds if and only if some shift `n ↦ w (n + M)` satisfies
`IsStrictPavlovGapGrowth d`. -/
theorem isPavlovGapGrowth_iff_exists_shift {d : ℕ} {w : ℕ → ℕ} :
    IsPavlovGapGrowth d w ↔ ∃ M : ℕ, IsStrictPavlovGapGrowth d (fun n ↦ w (n + M)) := by
  constructor
  · rintro ⟨⟨M₀, hmono⟩, hev⟩
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hev
    let M : ℕ := max M₀ M₁
    refine ⟨M, fun a b hab ↦ hmono ((le_max_left M₀ M₁).trans (Nat.le_add_left M a))
      ((le_max_left M₀ M₁).trans (Nat.le_add_left M b)) (Nat.add_lt_add_right hab M),
      fun n ↦ (hM₁ (n + M) ((le_max_right M₀ M₁).trans (Nat.le_add_left M n))).1,
      Eventually.of_forall fun n ↦ ?_⟩
    simpa only [Nat.add_right_comm n 1 M] using
      (hM₁ (n + M) ((le_max_right M₀ M₁).trans (Nat.le_add_left M n))).2
  · rintro ⟨M, hstrict, hpos, hev⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    refine ⟨⟨M, fun a ha b hb hab ↦ ?_⟩, eventually_atTop.mpr ⟨M + N₀, fun n hn ↦ ?_⟩⟩
    · rw [Set.mem_Ici] at ha hb
      have hstep := hstrict (show a - M < b - M by omega)
      dsimp only at hstep
      rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at hstep
    · have hMn : M ≤ n := by omega
      have hp := hpos (n - M)
      have hg := hN₀ (n - M) (by omega)
      dsimp only at hp hg
      rw [Nat.sub_add_cancel hMn] at hp
      rw [show n - M + 1 + M = n + 1 by omega, Nat.sub_add_cancel hMn] at hg
      exact ⟨hp, hg⟩

private lemma add_le_of_strictMonoOn_Ici {w : ℕ → ℕ} {M : ℕ} (hw : StrictMonoOn w (Set.Ici M)) :
    ∀ k : ℕ, w M + k ≤ w (M + k)
  | 0 => le_rfl
  | k + 1 => by
    have ih := add_le_of_strictMonoOn_Ici hw k
    have hlt := hw (Nat.le_add_right M k) (Nat.le_add_right M (k + 1)) (by omega)
    omega

/-- Under `IsPavlovGapGrowth d w`, the consecutive gaps $w(n + 1) - w(n)$ diverge to $+\infty$. -/
theorem tendsto_sub_atTop_of_isPavlovGapGrowth {d : ℕ} {w : ℕ → ℕ} (hw : IsPavlovGapGrowth d w) :
    Tendsto (fun n : ℕ ↦ w (n + 1) - w n) atTop atTop := by
  obtain ⟨⟨M₀, hmono⟩, hev⟩ := hw
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hev
  refine tendsto_atTop_atTop.mpr fun G ↦ ⟨max M₁ (M₀ + G ^ (d + 1)), fun n hn ↦ ?_⟩
  have hpow_gt := (hM₁ n ((le_max_left _ _).trans hn)).2
  have hn₀ : M₀ + G ^ (d + 1) ≤ n := (le_max_right _ _).trans hn
  have hstep := add_le_of_strictMonoOn_Ici hmono (n + 1 - M₀)
  rw [show M₀ + (n + 1 - M₀) = n + 1 by omega] at hstep
  have hlt_pow : G ^ (d + 1) < (w (n + 1) - w n) ^ (d + 1) := lt_of_le_of_lt (by omega) hpow_gt
  by_contra hlt; push Not at hlt
  exact (not_le_of_gt hlt_pow) (Nat.pow_le_pow_left hlt.le (d + 1))

/-- Every sequence $w : \mathbb{N} \to \mathbb{N}$ satisfying `IsPavlovGapGrowth d w` has range of
upper Banach density $0$. -/
theorem upperBanachDensityNat_range_eq_zero_of_isPavlovGapGrowth {d : ℕ} {w : ℕ → ℕ}
    (hw : IsPavlovGapGrowth d w) :
    Dynamics.upperBanachDensityNat (Set.range w) = 0 :=
  Dynamics.upperBanachDensityNat_range_eq_zero_of_tendsto_sub_atTop hw.1
    (tendsto_sub_atTop_of_isPavlovGapGrowth hw)

private lemma exists_subshift_moebius_of_strictMonoOn_zero_density {p : ℕ → ℕ}
    (hmono : ∃ M : ℕ, StrictMonoOn p (Set.Ici M))
    (hdens : Dynamics.upperBanachDensityNat (Set.range p) = 0) :
    ∃ (X : Subshift (Fin 3) ℤ) (x₀ : X),
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 ∧
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) *
        subshiftOriginSignContinuousMap X ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) /
        (N : ℝ)) atTop (𝓝 (6 / Real.pi ^ 2)) ∧
      ¬ Dynamics.SatisfiesSeqSarnakDisjointness (Dynamics.subshiftShiftHomeomorph X) p := by
  let _ : UniformSpace (Fin 3) := ⊥
  have _ : DiscreteUniformity (Fin 3) := ⟨rfl⟩
  obtain ⟨X, hmin₁, hmin₂, hent, hunr⟩ :=
    exists_minimal_zeroEntropy_subshift_unrestricted_on (A := Fin 3) hdens
  have hent_sub : @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
      ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 := by
    rw [Dynamics.coverEntropy_subshiftShiftHomeomorph X, hent]
  have hinj := exists_injOn_Ici_of_exists_strictMonoOn_Ici hmono
  obtain ⟨x₀, hmoeb⟩ := tendsto_moebius_correlation_six_div_pi_sq_of_unrestricted hinj hunr
  exact ⟨X, x₀, hmin₁, hmin₂, hent_sub, hmoeb,
    not_satisfiesSeqSarnakDisjointness_of_unrestricted hinj hunr⟩

/-- Every sequence $w : \mathbb{N} \to \mathbb{N}$ satisfying `IsPavlovGapGrowth d w` admits a
minimal zero-entropy subshift $X \subseteq (\mathrm{Fin}\,3)^{\mathbb{Z}}$ and $x_0 \in X$ whose
Möbius correlation along $w$ converges to $6 / \pi^2$, refuting sequential Sarnak disjointness. -/
theorem exists_minimal_zeroEntropy_subshift_moebius_of_isPavlovGapGrowth {d : ℕ} {w : ℕ → ℕ}
    (hw : IsPavlovGapGrowth d w) :
    ∃ (X : Subshift (Fin 3) ℤ) (x₀ : X),
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 ∧
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) *
        subshiftOriginSignContinuousMap X ((Dynamics.subshiftShiftHomeomorph X ^ (w n : ℤ)) x₀)) /
        (N : ℝ)) atTop (𝓝 (6 / Real.pi ^ 2)) ∧
      ¬ Dynamics.SatisfiesSeqSarnakDisjointness (Dynamics.subshiftShiftHomeomorph X) w :=
  exists_subshift_moebius_of_strictMonoOn_zero_density hw.1
    (upperBanachDensityNat_range_eq_zero_of_isPavlovGapGrowth hw)

/-! ### 2. Polynomial Gap-Growth Dichotomy and Degree-`1` Counterexample -/

private lemma pow_add_pred_pow_le_succ_pow {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m ^ k + m ^ (k - 1) ≤ (m + 1) ^ k := by
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  calc m ^ k + m ^ (k - 1) = m ^ (k - 1) * (m + 1) := by nth_rw 1 [← hk_eq]; rw [pow_succ]; ring
    _ ≤ (m + 1) ^ (k - 1) * (m + 1) :=
        Nat.mul_le_mul_right (m + 1) (Nat.pow_le_pow_left (Nat.le_succ m) (k - 1))
    _ = (m + 1) ^ k := by rw [← pow_succ, hk_eq]

/-- Every polynomial $P \in \mathbb{N}[X]$ of degree at least $2$ satisfies
`IsStrictPavlovGapGrowth d (fun n ↦ P.eval (n + 1))` for some $d \in \mathbb{N}$. -/
theorem exists_isStrictPavlovGapGrowth_eval_succ_of_two_le_degree {P : Polynomial ℕ}
    (hdeg : (2 : WithBot ℕ) ≤ P.degree) :
    ∃ d : ℕ, IsStrictPavlovGapGrowth d (fun n ↦ P.eval (n + 1)) := by
  cases hk : P.degree with
  | bot => rw [hk] at hdeg; exact absurd hdeg (by decide)
  | coe k =>
    have hk2 : 2 ≤ k := WithBot.coe_le_coe.mp (hk ▸ hdeg)
    have hcoeff_ne : P.coeff k ≠ 0 := Polynomial.coeff_ne_zero_of_eq_degree hk
    have hk_supp : k ∈ P.support := Polynomial.mem_support_iff.mpr hcoeff_ne
    have hcoeff_pos : 1 ≤ P.coeff k := Nat.pos_of_ne_zero hcoeff_ne
    have hsupp_le : ∀ i ∈ P.support, i ≤ k := fun i hi ↦ by
      have hle := Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
      rw [hk] at hle; exact WithBot.coe_le_coe.mp hle
    have hstrict := Dynamics.strictMono_eval_of_two_le_degree hdeg
    let C : ℕ := (∑ i ∈ P.support, P.coeff i) * 2 ^ k
    refine ⟨k, fun a b hab ↦ hstrict (Nat.add_lt_add_right hab 1),
      fun n ↦ lt_of_le_of_lt (Nat.zero_le _) (hstrict (Nat.succ_pos n)),
      (eventually_ge_atTop C).mono fun n hn ↦ ?_⟩
    let m : ℕ := n + 1
    have hm_pos : 1 ≤ m := Nat.succ_pos n
    have hgap_ge : m ^ (k - 1) ≤ P.eval (m + 1) - P.eval m := by
      have hle_eval : P.eval m + m ^ (k - 1) ≤ P.eval (m + 1) := by
        rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
        change (∑ i ∈ P.support, P.coeff i * m ^ i) + m ^ (k - 1) ≤
          ∑ i ∈ P.support, P.coeff i * (m + 1) ^ i
        rw [← Finset.add_sum_erase _ _ hk_supp,
          ← Finset.add_sum_erase _ (fun i ↦ P.coeff i * (m + 1) ^ i) hk_supp]
        have hlead : P.coeff k * m ^ k + m ^ (k - 1) ≤ P.coeff k * (m + 1) ^ k :=
          calc P.coeff k * m ^ k + m ^ (k - 1)
              ≤ P.coeff k * (m ^ k + m ^ (k - 1)) := by
                rw [Nat.mul_add]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hcoeff_pos) _
            _ ≤ P.coeff k * (m + 1) ^ k :=
                Nat.mul_le_mul_left _ (pow_add_pred_pow_le_succ_pow (by omega) m)
        have hrest : ∑ i ∈ P.support.erase k, P.coeff i * m ^ i ≤
            ∑ i ∈ P.support.erase k, P.coeff i * (m + 1) ^ i :=
          Finset.sum_le_sum fun i _ ↦
            Nat.mul_le_mul_left (P.coeff i) (Nat.pow_le_pow_left (Nat.le_succ m) i)
        omega
      omega
    have heval_le : P.eval (m + 1) ≤ C * m ^ k := by
      rw [Polynomial.eval_eq_sum]
      change ∑ i ∈ P.support, P.coeff i * (m + 1) ^ i ≤
        ((∑ i ∈ P.support, P.coeff i) * 2 ^ k) * m ^ k
      refine (Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left (P.coeff i) <|
        (Nat.pow_le_pow_right (by omega) (hsupp_le i hi)).trans
          ((Nat.pow_le_pow_left (by omega) k).trans_eq (Nat.mul_pow 2 m k))).trans_eq ?_
      rw [← Finset.sum_mul, Nat.mul_assoc]
    calc P.eval (m + 1) ≤ C * m ^ k := heval_le
      _ < m * m ^ k := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hn) (pow_pos hm_pos k)
      _ = m ^ (k + 1) := by rw [pow_succ']
      _ ≤ m ^ ((k - 1) * (k + 1)) :=
          Nat.pow_le_pow_right hm_pos (Nat.le_mul_of_pos_left (k + 1) (by omega))
      _ = (m ^ (k - 1)) ^ (k + 1) := pow_mul m (k - 1) (k + 1)
      _ ≤ (P.eval (m + 1) - P.eval m) ^ (k + 1) := Nat.pow_le_pow_left hgap_ge (k + 1)

/-- Every polynomial $P \in \mathbb{N}[X]$ of degree at least $2$ satisfies
`IsPavlovGapGrowth d (fun n ↦ P.eval n)` for some $d \in \mathbb{N}$. -/
theorem exists_isPavlovGapGrowth_eval_of_two_le_degree {P : Polynomial ℕ}
    (hdeg : (2 : WithBot ℕ) ≤ P.degree) :
    ∃ d : ℕ, IsPavlovGapGrowth d (fun n ↦ P.eval n) := by
  obtain ⟨d, hd⟩ := exists_isStrictPavlovGapGrowth_eval_succ_of_two_le_degree hdeg
  exact ⟨d, isPavlovGapGrowth_iff_exists_shift.mpr ⟨1, hd⟩⟩

private lemma coeff_one_pos_of_degree_eq_one {P : Polynomial ℕ} (hdeg : P.degree = 1) :
    0 < P.coeff 1 :=
  Nat.pos_of_ne_zero (Polynomial.coeff_ne_zero_of_eq_degree hdeg)

private lemma eval_eq_of_degree_eq_one {P : Polynomial ℕ} (hdeg : P.degree = 1) (n : ℕ) :
    P.eval n = P.coeff 0 + P.coeff 1 * n := by
  have hsub : P.support ⊆ ({0, 1} : Finset ℕ) := fun i hi ↦ by
    have hle := Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
    rw [hdeg] at hle; have hi1 : i ≤ 1 := WithBot.coe_le_coe.mp hle
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [Polynomial.eval_eq_sum]
  change ∑ i ∈ P.support, P.coeff i * n ^ i = P.coeff 0 + P.coeff 1 * n
  rw [Finset.sum_subset hsub (fun i _ hi ↦ by rw [Polynomial.notMem_support_iff.mp hi, zero_mul])]
  simp

/-- Every degree-$1$ polynomial $P \in \mathbb{N}[X]$ induces a strictly increasing evaluation map
`n ↦ P.eval n` on $\mathbb{N}$. -/
theorem strictMono_eval_of_degree_eq_one {P : Polynomial ℕ} (hdeg : P.degree = 1) :
    StrictMono (fun n : ℕ ↦ P.eval n) := fun a b hab ↦ by
  dsimp only
  rw [eval_eq_of_degree_eq_one hdeg a, eval_eq_of_degree_eq_one hdeg b]
  exact Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left hab (coeff_one_pos_of_degree_eq_one hdeg)) (P.coeff 0)

/-- **Degree-$1$ Gap-Growth Counterexample**: for every degree-$1$ polynomial $P \in \mathbb{N}[X]$
and every $d \in \mathbb{N}$, `n ↦ P.eval n` fails `IsPavlovGapGrowth d`, since consecutive gaps
equal the constant $P.\mathrm{coeff}\,1$ while $P(n + 1) \to \infty$. -/
theorem not_isPavlovGapGrowth_eval_of_degree_eq_one {P : Polynomial ℕ} (hdeg : P.degree = 1)
    (d : ℕ) : ¬ IsPavlovGapGrowth d (fun n : ℕ ↦ P.eval n) := by
  intro hw
  have hc : 1 ≤ P.coeff 1 := coeff_one_pos_of_degree_eq_one hdeg
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hw.2
  let n : ℕ := max N₀ (P.coeff 1 ^ (d + 1))
  have hlt := (hN₀ n (le_max_left _ _)).2
  dsimp only at hlt
  rw [eval_eq_of_degree_eq_one hdeg (n + 1), eval_eq_of_degree_eq_one hdeg n] at hlt
  have hexp : P.coeff 0 + P.coeff 1 * (n + 1) = (P.coeff 0 + P.coeff 1 * n) + P.coeff 1 := by ring
  rw [show P.coeff 0 + P.coeff 1 * (n + 1) - (P.coeff 0 + P.coeff 1 * n) = P.coeff 1 by omega]
    at hlt
  have hn_ge : P.coeff 1 ^ (d + 1) ≤ n := le_max_right _ _
  have hmul_ge : n + 1 ≤ P.coeff 1 * (n + 1) := Nat.le_mul_of_pos_left (n + 1) hc
  omega

/-- No index shift `n ↦ P.eval (n + M)` of a degree-$1$ polynomial $P \in \mathbb{N}[X]$ satisfies
`IsStrictPavlovGapGrowth d` for any $d, M \in \mathbb{N}$. -/
theorem not_isStrictPavlovGapGrowth_eval_shift_of_degree_eq_one {P : Polynomial ℕ}
    (hdeg : P.degree = 1) (d M : ℕ) :
    ¬ IsStrictPavlovGapGrowth d (fun n : ℕ ↦ P.eval (n + M)) :=
  fun h ↦ not_isPavlovGapGrowth_eval_of_degree_eq_one hdeg d
    (isPavlovGapGrowth_iff_exists_shift.mpr ⟨M, h⟩)

/-- For every degree-$1$ polynomial $P \in \mathbb{N}[X]$, the value set $\{P(n) \mid n \in
\mathbb{N}\}$ has exact upper Banach density $1 / P.\mathrm{coeff}\,1$. -/
theorem upperBanachDensityNat_range_eval_eq_inv_of_degree_eq_one {P : Polynomial ℕ}
    (hdeg : P.degree = 1) :
    Dynamics.upperBanachDensityNat (Set.range fun n : ℕ ↦ P.eval n) = 1 / (P.coeff 1 : ℝ) := by
  classical
  let S : Set ℕ := Set.range fun n : ℕ ↦ P.eval n
  have ha_pos : 0 < P.coeff 1 := coeff_one_pos_of_degree_eq_one hdeg
  have hmax : ∀ m : ℕ, Dynamics.maxNatIntervalCount S (P.coeff 1 * m) = m := fun m ↦ by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨k, rfl⟩
      dsimp only; rw [Dynamics.natIntervalCount_def]
      refine (Finset.card_le_card_of_injOn (fun x ↦ (x - k) / P.coeff 1) ?_ ?_).trans_eq
        (Finset.card_range m)
      · intro x hx
        obtain ⟨hx_ico, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        rw [Finset.mem_Ico] at hx_ico; rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (by omega)
      · have hstep_lt : ∀ {u v : ℕ}, u < v → k ≤ P.coeff 0 + P.coeff 1 * u →
            (P.coeff 0 + P.coeff 1 * u - k) / P.coeff 1 <
              (P.coeff 0 + P.coeff 1 * v - k) / P.coeff 1 := fun {u v} huv hku ↦ by
          have hle : (P.coeff 0 + P.coeff 1 * u - k) + P.coeff 1 ≤
              P.coeff 0 + P.coeff 1 * v - k := by
            have := Nat.mul_le_mul_left (P.coeff 1) huv; have := Nat.mul_succ (P.coeff 1) u; omega
          have hdiv := Nat.div_le_div_right (c := P.coeff 1) hle
          rw [Nat.add_div_right _ ha_pos] at hdiv; omega
        intro x₁ hx₁ x₂ hx₂ hq
        obtain ⟨hx₁_ico, ⟨n₁, rfl⟩⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)
        obtain ⟨hx₂_ico, ⟨n₂, rfl⟩⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)
        rw [Finset.mem_Ico] at hx₁_ico hx₂_ico; dsimp only at hx₁_ico hx₂_ico hq ⊢
        rw [eval_eq_of_degree_eq_one hdeg n₁] at hx₁_ico hq ⊢
        rw [eval_eq_of_degree_eq_one hdeg n₂] at hx₂_ico hq ⊢
        rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
        · exact absurd hq (hstep_lt hlt hx₁_ico.1).ne
        · rfl
        · exact absurd hq.symm (hstep_lt hgt hx₂_ico.1).ne
    · refine ((Finset.card_range m).symm.trans_le ?_).trans
        (Dynamics.natIntervalCount_le_maxNatIntervalCount S (P.coeff 0) (P.coeff 1 * m))
      rw [Dynamics.natIntervalCount_def]
      refine Finset.card_le_card_of_injOn (fun j ↦ P.eval j) ?_
        (strictMono_eval_of_degree_eq_one hdeg).injective.injOn
      intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]; dsimp only
      rw [eval_eq_of_degree_eq_one hdeg j]
      exact ⟨⟨Nat.le_add_right _ _,
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hj ha_pos) _⟩, j,
        eval_eq_of_degree_eq_one hdeg j⟩
  have hsubseq : Tendsto (fun m : ℕ ↦ P.coeff 1 * (m + 1)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ ha_pos)) tendsto_id
  have hlim := (Dynamics.tendsto_maxNatIntervalCount_div S).comp hsubseq
  have hconst : ((fun n : ℕ ↦ (Dynamics.maxNatIntervalCount S n : ℝ) / (n : ℝ)) ∘
      fun m : ℕ ↦ P.coeff 1 * (m + 1)) = fun _ ↦ (1 / (P.coeff 1 : ℝ)) := by
    ext m; simp only [Function.comp_apply, hmax (m + 1)]
    have ha_ne : (P.coeff 1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- For every degree-$1$ polynomial $P \in \mathbb{N}[X]$, $\{P(n) \mid n \in \mathbb{N}\}$ has
strictly positive upper Banach density. -/
theorem pos_upperBanachDensityNat_range_eval_of_degree_eq_one {P : Polynomial ℕ}
    (hdeg : P.degree = 1) :
    0 < Dynamics.upperBanachDensityNat (Set.range fun n : ℕ ↦ P.eval n) := by
  rw [upperBanachDensityNat_range_eval_eq_inv_of_degree_eq_one hdeg]
  have hc : (0 : ℝ) < (P.coeff 1 : ℝ) := Nat.cast_pos.mpr (coeff_one_pos_of_degree_eq_one hdeg)
  positivity

/-- Over any finite nontrivial discrete-uniformity alphabet $A$, no subshift $X \subseteq
A^{\mathbb{Z}}$ that is unrestricted along the value set of a degree-$1$ polynomial $P \in
\mathbb{N}[X]$ has zero topological entropy. -/
theorem coverEntropy_ne_zero_of_unrestricted_eval_of_degree_eq_one {A : Type*} [UniformSpace A]
    [DiscreteUniformity A] [Finite A] [Nontrivial A] {P : Polynomial ℕ} (hdeg : P.degree = 1)
    {X : Subshift A ℤ} (hu : ∀ u : ℕ → A, ∃ x ∈ X, ∀ s ∈ Set.range (fun n : ℕ ↦ P.eval n),
      x (s : ℤ) = u s) :
    Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift A) (X : Set (ℤ → A)) ≠ 0 :=
  coverEntropy_ne_zero_of_pos_upperBanachDensityNat
    (pos_upperBanachDensityNat_range_eval_of_degree_eq_one hdeg) hu

/-! ### 3. Fractional-Power Growth `natFloorRpow` ($\lfloor n^\beta \rfloor$, $\beta > 1$) -/

private lemma strictMonoOn_Ici_of_lt_succ {f : ℕ → ℕ} {M : ℕ} (h : ∀ n ≥ M, f n < f (n + 1)) :
    StrictMonoOn f (Set.Ici M) := by
  have hadd : ∀ {a : ℕ}, M ≤ a → ∀ k : ℕ, f a < f (a + k + 1) := by
    intro a ha k; induction k with
    | zero => exact h a ha
    | succ k ih =>
      exact ih.trans (by rw [show a + (k + 1) + 1 = (a + k + 1) + 1 by omega]; exact h _ (by omega))
  intro a ha b _ hab; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab; exact hadd ha k

private lemma floor_lt_and_sub_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a + 1 ≤ b) :
    ⌊a⌋₊ < ⌊b⌋₊ ∧ b - a - 1 ≤ ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) ∧
      ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) ≤ b - a + 1 := by
  have hfa_le : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
  have ha_lt : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
  have hfb_le : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
  have hb_lt : b < (⌊b⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one b
  have hlt : ⌊a⌋₊ < ⌊b⌋₊ := Nat.lt_of_succ_le (Nat.le_floor (by push_cast; linarith))
  rw [Nat.cast_sub hlt.le]; exact ⟨hlt, by linarith, by linarith⟩

/-- Natural-number floor of real fractional power: `natFloorRpow β n = ⌊(n : ℝ) ^ β⌋₊`. -/
noncomputable def natFloorRpow (β : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ β⌋₊

/-- Definitional unfolding of `Papers.arxiv_2308_08013.natFloorRpow`. -/
theorem natFloorRpow_def (β : ℝ) (n : ℕ) : natFloorRpow β n = ⌊(n : ℝ) ^ β⌋₊ := rfl

@[simp, grind =]
theorem natFloorRpow_one (β : ℝ) : natFloorRpow β 1 = 1 := by simp [natFloorRpow_def]

@[simp, grind =]
theorem natFloorRpow_zero_of_ne_zero {β : ℝ} (hβ : β ≠ 0) : natFloorRpow β 0 = 0 := by
  simp [natFloorRpow_def, Real.zero_rpow hβ]

@[simp, grind =]
theorem natFloorRpow_natCast (k n : ℕ) : natFloorRpow (k : ℝ) n = n ^ k := by
  rw [natFloorRpow_def, Real.rpow_natCast]; exact_mod_cast Nat.floor_natCast (n ^ k)

private lemma rpow_succ_sub_bounds {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    β * (n : ℝ) ^ (β - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ β - (n : ℝ) ^ β ∧
      ((n + 1 : ℕ) : ℝ) ^ β - (n : ℝ) ^ β ≤ β * ((n + 1 : ℕ) : ℝ) ^ (β - 1) := by
  have hn_lt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ β)
    (fun x : ℝ ↦ β * x ^ (β - 1)) hn_lt
    (Real.differentiable_rpow_const hβ.le).continuous.continuousOn
    (fun _ _ ↦ Real.hasDerivAt_rpow_const (Or.inr hβ.le))
  rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one] at hslope
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hβ1 : 0 ≤ β - 1 := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hlow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0 hc.1.le hβ1) hβ0
  have hhigh := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hn0.trans hc.1.le) hc.2.le hβ1) hβ0
  exact ⟨by linarith, by linarith⟩

/-- For every real exponent $\beta > 1$, `natFloorRpow β` is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_natFloorRpow {β : ℝ} (hβ : 1 < β) : StrictMono (natFloorRpow β) := by
  have hstep : ∀ n : ℕ, natFloorRpow β n < natFloorRpow β (n + 1) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [natFloorRpow_zero_of_ne_zero (by linarith), zero_add, natFloorRpow_one]; exact zero_lt_one
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hdiff := (rpow_succ_sub_bounds hβ n).1
      have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ (β - 1) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by linarith)
      have hgap : (n : ℝ) ^ β + 1 ≤ ((n + 1 : ℕ) : ℝ) ^ β := by nlinarith
      exact (floor_lt_and_sub_bounds (Real.rpow_nonneg (Nat.cast_nonneg n) β) hgap).1
  exact fun a b hab ↦
    strictMonoOn_Ici_of_lt_succ (M := 0) (fun n _ ↦ hstep n) (Nat.zero_le a) (Nat.zero_le b) hab

/-- For every real exponent $\beta > 1$, `natFloorRpow β` is strictly increasing on some ray
$[M, \infty)$. -/
theorem exists_strictMonoOn_natFloorRpow {β : ℝ} (hβ : 1 < β) :
    ∃ M : ℕ, StrictMonoOn (natFloorRpow β) (Set.Ici M) :=
  ⟨0, (strictMono_natFloorRpow hβ).strictMonoOn _⟩

/-- For every real exponent $\beta > 1$, the consecutive gaps
`natFloorRpow β (n + 1) - natFloorRpow β n` diverge to $+\infty$. -/
theorem tendsto_natFloorRpow_succ_sub_atTop {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun n : ℕ ↦ natFloorRpow β (n + 1) - natFloorRpow β n) atTop atTop := by
  have hrpow_top : Tendsto (fun n : ℕ ↦ β * (n : ℝ) ^ (β - 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith)
      ((tendsto_rpow_atTop (by linarith : 0 < β - 1)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_atTop.mpr fun G ↦ ?_
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hrpow_top ((G : ℝ) + 1)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hdiff := (rpow_succ_sub_bounds hβ n).1
  have hge := hN₀ n hn
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hgap : (n : ℝ) ^ β + 1 ≤ ((n + 1 : ℕ) : ℝ) ^ β := by linarith
  have hfloor := (floor_lt_and_sub_bounds (Real.rpow_nonneg (Nat.cast_nonneg n) β) hgap).2.1
  have hcast : (G : ℝ) ≤ ((natFloorRpow β (n + 1) - natFloorRpow β n : ℕ) : ℝ) := by
    rw [natFloorRpow_def, natFloorRpow_def]; linarith
  exact Nat.cast_le.mp hcast

/-- For every real exponent $\beta > 1$, the range of `natFloorRpow β` has upper Banach density
$0$. -/
theorem upperBanachDensityNat_range_natFloorRpow_eq_zero {β : ℝ} (hβ : 1 < β) :
    Dynamics.upperBanachDensityNat (Set.range (natFloorRpow β)) = 0 :=
  Dynamics.upperBanachDensityNat_range_eq_zero_of_tendsto_sub_atTop
    (exists_strictMonoOn_natFloorRpow hβ) (tendsto_natFloorRpow_succ_sub_atTop hβ)

/-- For every real exponent $\beta > 1$, there exists $d \in \mathbb{N}$ such that
`n ↦ natFloorRpow β (n + 1)` satisfies `IsStrictPavlovGapGrowth d`. -/
theorem exists_isStrictPavlovGapGrowth_natFloorRpow_succ {β : ℝ} (hβ : 1 < β) :
    ∃ d : ℕ, IsStrictPavlovGapGrowth d (fun n ↦ natFloorRpow β (n + 1)) := by
  have hβ1_pos : 0 < β - 1 := by linarith
  obtain ⟨d, hd⟩ := exists_nat_gt (β / (β - 1))
  have hγ_pos : 0 < (β - 1) * ((d : ℝ) + 1) - β := by
    have hmul : β < (d : ℝ) * (β - 1) := (div_lt_iff₀ hβ1_pos).mp hd; nlinarith
  let γ : ℝ := (β - 1) * ((d : ℝ) + 1) - β
  have hmono := strictMono_natFloorRpow hβ
  refine ⟨d, fun a b hab ↦ hmono (Nat.add_lt_add_right hab 1), fun n ↦ ?_, ?_⟩
  · have h1 := hmono.monotone (Nat.succ_le_succ (Nat.zero_le n))
    rw [natFloorRpow_one] at h1; exact lt_of_lt_of_le zero_lt_one h1
  · have htop₁ : Tendsto (fun m : ℕ ↦ β * (m : ℝ) ^ (β - 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith)
        ((tendsto_rpow_atTop hβ1_pos).comp tendsto_natCast_atTop_atTop)
    have htop₂ : Tendsto (fun m : ℕ ↦ (β / 2) ^ (d + 1) * (m : ℝ) ^ γ) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        ((tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop)
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp htop₁ 2
    obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp htop₂ ((2 : ℝ) ^ β + 1)
    refine (eventually_ge_atTop (max N₁ N₂)).mono fun n hn ↦ ?_
    let m : ℕ := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h2_le : 2 ≤ β * (m : ℝ) ^ (β - 1) :=
      hN₁ m (((le_max_left N₁ N₂).trans hn).trans (Nat.le_succ n))
    have hcoef_gt : (2 : ℝ) ^ β < (β / 2) ^ (d + 1) * (m : ℝ) ^ γ := by
      linarith [hN₂ m (((le_max_right N₁ N₂).trans hn).trans (Nat.le_succ n))]
    have hdiff := (rpow_succ_sub_bounds hβ m).1
    have hgap1 : (m : ℝ) ^ β + 1 ≤ ((m + 1 : ℕ) : ℝ) ^ β := by linarith
    have hfloor_low := (floor_lt_and_sub_bounds (Real.rpow_nonneg hm_pos.le β) hgap1).2.1
    have hsub_ge : (β / 2) * (m : ℝ) ^ (β - 1) ≤
        ((natFloorRpow β (m + 1) - natFloorRpow β m : ℕ) : ℝ) := by
      rw [natFloorRpow_def, natFloorRpow_def]; linarith
    have hpow_low : (β / 2) ^ (d + 1) * (m : ℝ) ^ γ * (m : ℝ) ^ β ≤
        (((natFloorRpow β (m + 1) - natFloorRpow β m) ^ (d + 1) : ℕ) : ℝ) := by
      calc (β / 2) ^ (d + 1) * (m : ℝ) ^ γ * (m : ℝ) ^ β
          = (β / 2) ^ (d + 1) * (m : ℝ) ^ (γ + β) := by rw [mul_assoc, ← Real.rpow_add hm_pos]
        _ = (β / 2) ^ (d + 1) * (m : ℝ) ^ ((β - 1) * ((d : ℝ) + 1)) := by
            congr 2; dsimp only [γ]; ring
        _ = ((β / 2) * (m : ℝ) ^ (β - 1)) ^ (d + 1) := by
            rw [Real.rpow_mul hm_pos.le, ← Nat.cast_add_one, Real.rpow_natCast, mul_pow]
        _ ≤ (((natFloorRpow β (m + 1) - natFloorRpow β m) ^ (d + 1) : ℕ) : ℝ) := by
            push_cast; exact pow_le_pow_left₀ (by positivity) hsub_ge (d + 1)
    have hm_two : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast (show m + 1 ≤ 2 * m by omega)
    have hval_up : (natFloorRpow β (m + 1) : ℝ) ≤ (2 : ℝ) ^ β * (m : ℝ) ^ β := by
      rw [natFloorRpow_def]
      exact (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) β)).trans
        ((Real.rpow_le_rpow (Nat.cast_nonneg _) hm_two (by linarith)).trans_eq
          (Real.mul_rpow zero_le_two hm_pos.le))
    exact Nat.cast_lt.mp <| lt_of_le_of_lt hval_up <|
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hcoef_gt (Real.rpow_pos_of_pos hm_pos β)) hpow_low

/-- For every real exponent $\beta > 1$, there exists $d \in \mathbb{N}$ such that `natFloorRpow β`
satisfies `IsPavlovGapGrowth d`. -/
theorem exists_isPavlovGapGrowth_natFloorRpow {β : ℝ} (hβ : 1 < β) :
    ∃ d : ℕ, IsPavlovGapGrowth d (natFloorRpow β) := by
  obtain ⟨d, hd⟩ := exists_isStrictPavlovGapGrowth_natFloorRpow_succ hβ
  exact ⟨d, isPavlovGapGrowth_iff_exists_shift.mpr ⟨1, hd⟩⟩

/-- For every real exponent $\beta > 1$, there exist a minimal zero-entropy subshift
$X \subseteq (\mathrm{Fin}\,3)^{\mathbb{Z}}$ and $x_0 \in X$ whose Möbius correlation along
`natFloorRpow β` converges to $6 / \pi^2$, refuting sequential Sarnak disjointness. -/
theorem exists_minimal_zeroEntropy_subshift_moebius_natFloorRpow_six_div_pi_sq {β : ℝ}
    (hβ : 1 < β) :
    ∃ (X : Subshift (Fin 3) ℤ) (x₀ : X),
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 ∧
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) *
        subshiftOriginSignContinuousMap X
          ((Dynamics.subshiftShiftHomeomorph X ^ (natFloorRpow β n : ℤ)) x₀)) / (N : ℝ))
        atTop (𝓝 (6 / Real.pi ^ 2)) ∧
      ¬ Dynamics.SatisfiesSeqSarnakDisjointness (Dynamics.subshiftShiftHomeomorph X)
          (natFloorRpow β) :=
  exists_subshift_moebius_of_strictMonoOn_zero_density (exists_strictMonoOn_natFloorRpow hβ)
    (upperBanachDensityNat_range_natFloorRpow_eq_zero hβ)

/-- Explicit specialization to $\beta = 101 / 100$ ($\lfloor n^{1.01} \rfloor$): there exist a
minimal zero-entropy subshift $X \subseteq (\mathrm{Fin}\,3)^{\mathbb{Z}}$ and $x_0 \in X$ whose
Möbius correlation along `natFloorRpow (101 / 100)` converges to $6 / \pi^2$. -/
theorem exists_minimal_zeroEntropy_subshift_moebius_natFloorRpow_101_div_100 :
    ∃ (X : Subshift (Fin 3) ℤ) (x₀ : X),
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 ∧
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) *
        subshiftOriginSignContinuousMap X
          ((Dynamics.subshiftShiftHomeomorph X ^ (natFloorRpow (101 / 100) n : ℤ)) x₀)) /
        (N : ℝ)) atTop (𝓝 (6 / Real.pi ^ 2)) ∧
      ¬ Dynamics.SatisfiesSeqSarnakDisjointness (Dynamics.subshiftShiftHomeomorph X)
          (natFloorRpow (101 / 100)) :=
  exists_minimal_zeroEntropy_subshift_moebius_natFloorRpow_six_div_pi_sq (by norm_num)

/-! ### 4. Quasilinear Separation Witness `natFloorMulLog` ($\lfloor n \ln n \rfloor$) -/

/-- Quasilinear sparse sequence `natFloorMulLog n = ⌊(n : ℝ) * Real.log (n : ℝ)⌋₊`. -/
noncomputable def natFloorMulLog (n : ℕ) : ℕ := ⌊(n : ℝ) * Real.log (n : ℝ)⌋₊

/-- Definitional unfolding of `Papers.arxiv_2308_08013.natFloorMulLog`. -/
theorem natFloorMulLog_def (n : ℕ) : natFloorMulLog n = ⌊(n : ℝ) * Real.log (n : ℝ)⌋₊ := rfl

@[simp, grind =]
theorem natFloorMulLog_zero : natFloorMulLog 0 = 0 := by simp [natFloorMulLog_def]

@[simp, grind =]
theorem natFloorMulLog_one : natFloorMulLog 1 = 0 := by simp [natFloorMulLog_def]

private lemma mul_log_succ_sub_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) + 1 ≤
        ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ) ∧
      ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ) ≤
        Real.log ((n + 1 : ℕ) : ℝ) + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_lt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x * Real.log x)
    (fun x : ℝ ↦ Real.log x + 1) hn_lt Real.continuous_mul_log.continuousOn
    (fun x hx ↦ Real.hasDerivAt_mul_log (hn_pos.trans hx.1).ne')
  rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one] at hslope
  exact ⟨by linarith [Real.log_le_log hn_pos hc.1.le],
    by linarith [Real.log_le_log (hn_pos.trans hc.1) hc.2.le]⟩

/-- The quasilinear sequence `natFloorMulLog` is strictly increasing on $[2, \infty)$. -/
theorem strictMonoOn_natFloorMulLog : StrictMonoOn natFloorMulLog (Set.Ici 2) := by
  refine strictMonoOn_Ici_of_lt_succ fun n hn ↦ ?_
  have hn1 : 1 ≤ n := by omega
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hdiff := (mul_log_succ_sub_bounds hn1).1
  have hgap : (n : ℝ) * Real.log (n : ℝ) + 1 ≤
      ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by linarith
  exact (floor_lt_and_sub_bounds (Real.mul_log_nonneg (Nat.one_le_cast.mpr hn1)) hgap).1

/-- The consecutive forward differences `natFloorMulLog (n + 1) - natFloorMulLog n` diverge to
$+\infty$. -/
theorem tendsto_natFloorMulLog_succ_sub_atTop :
    Tendsto (fun n : ℕ ↦ natFloorMulLog (n + 1) - natFloorMulLog n) atTop atTop := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_atTop.mpr fun G ↦ ?_
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hlog_top (G : ℝ)
  refine ⟨max 2 N₀, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hdiff := (mul_log_succ_sub_bounds hn1).1
  have hgap : (n : ℝ) * Real.log (n : ℝ) + 1 ≤
      ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by linarith
  have hlow := (floor_lt_and_sub_bounds (Real.mul_log_nonneg (Nat.one_le_cast.mpr hn1)) hgap).2.1
  have hge : (G : ℝ) ≤ Real.log (n : ℝ) := hN₀ n ((le_max_right _ _).trans hn)
  have hcast : (G : ℝ) ≤ ((natFloorMulLog (n + 1) - natFloorMulLog n : ℕ) : ℝ) := by
    rw [natFloorMulLog_def, natFloorMulLog_def]; linarith
  exact Nat.cast_le.mp hcast

/-- The range of `natFloorMulLog` ($\{\lfloor n \ln n \rfloor \mid n \in \mathbb{N}\}$) has upper
Banach density $0$. -/
theorem upperBanachDensityNat_range_natFloorMulLog_eq_zero :
    Dynamics.upperBanachDensityNat (Set.range natFloorMulLog) = 0 :=
  Dynamics.upperBanachDensityNat_range_eq_zero_of_tendsto_sub_atTop
    ⟨2, strictMonoOn_natFloorMulLog⟩ tendsto_natFloorMulLog_succ_sub_atTop

/-- **Quasilinear Gap-Growth Separation**: for every $d \in \mathbb{N}$, `natFloorMulLog` fails
`IsPavlovGapGrowth d`, because its consecutive gaps grow only logarithmically while
`natFloorMulLog (n + 1)` grows superlinearly. -/
theorem not_isPavlovGapGrowth_natFloorMulLog (d : ℕ) :
    ¬ IsPavlovGapGrowth d natFloorMulLog := by
  intro hw
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hw.2
  let m : ℕ := d + 1
  have hm_pos : 1 ≤ m := Nat.succ_pos d
  let K : ℝ := max 2 ((2 : ℝ) ^ m * (2 * (m : ℝ)) ^ (2 * m) + 1)
  let n : ℕ := max (max N₀ 2) (⌊Real.exp K⌋₊ + 1)
  have hn2 : 2 ≤ n := (le_max_right N₀ 2).trans (le_max_left _ _)
  have hn_exp : ⌊Real.exp K⌋₊ + 1 ≤ n := le_max_right _ _
  have hlt_nat : natFloorMulLog (n + 1) < (natFloorMulLog (n + 1) - natFloorMulLog n) ^ m :=
    (hN₀ n ((le_max_left N₀ 2).trans (le_max_left _ _))).2
  let x : ℝ := ((n + 1 : ℕ) : ℝ)
  have hx_pos : 0 < x := by positivity
  have hexp_lt_x : Real.exp K < x :=
    (Nat.lt_floor_add_one (Real.exp K)).trans_le ((by exact_mod_cast hn_exp : _ ≤ (n : ℝ)).trans
      (by dsimp only [x]; push_cast; linarith))
  have hK_lt_log : K < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hexp_lt_x
  have hlog_ge_two : 2 ≤ Real.log x := (le_max_left 2 _).trans hK_lt_log.le
  have hK_bound : (2 : ℝ) ^ m * (2 * (m : ℝ)) ^ (2 * m) + 1 ≤ K := le_max_right 2 _
  have hx_ge_two : 2 ≤ x := by dsimp only [x]; exact_mod_cast (show 2 ≤ n + 1 by omega)
  have hval_gt_x : x < (natFloorMulLog (n + 1) : ℝ) := by
    rw [natFloorMulLog_def]
    linarith [Nat.lt_floor_add_one (x * Real.log x), show x + 1 ≤ x * Real.log x by nlinarith]
  have hn1 : 1 ≤ n := by omega
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hdiff_bounds := mul_log_succ_sub_bounds hn1
  have hgap1 : (n : ℝ) * Real.log (n : ℝ) + 1 ≤ x * Real.log x := by
    dsimp only [x]; linarith [hdiff_bounds.1]
  have hsub_up : ((natFloorMulLog (n + 1) - natFloorMulLog n : ℕ) : ℝ) ≤ 2 * Real.log x := by
    have hup := (floor_lt_and_sub_bounds (Real.mul_log_nonneg (Nat.one_le_cast.mpr hn1)) hgap1).2.2
    rw [natFloorMulLog_def, natFloorMulLog_def]; dsimp only [x] at hup ⊢; linarith [hdiff_bounds.2]
  have hpow_up : (((natFloorMulLog (n + 1) - natFloorMulLog n) ^ m : ℕ) : ℝ) ≤
      (2 : ℝ) ^ m * (Real.log x) ^ m := by
    push_cast
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hsub_up m).trans_eq (mul_pow 2 (Real.log x) m)
  let t : ℝ := Real.log x / (2 * (m : ℝ))
  have hm_cast_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have ht_pos : 0 < t := div_pos (by linarith) hm_cast_pos
  have ht_pow_le_x : t ^ (2 * m) ≤ x := by
    calc t ^ (2 * m) ≤ (Real.exp t) ^ (2 * m) :=
          pow_le_pow_left₀ ht_pos.le (by linarith [Real.add_one_le_exp t]) (2 * m)
      _ = Real.exp (((2 * m : ℕ) : ℝ) * t) := (Real.exp_nat_mul t (2 * m)).symm
      _ = Real.exp (Real.log x) := by
          congr 1; dsimp only [t]; push_cast; field_simp [hm_cast_pos.ne']
      _ = x := Real.exp_log hx_pos
  have hlog_pow_gt : (2 : ℝ) ^ m * (2 * (m : ℝ)) ^ (2 * m) < (Real.log x) ^ m := by
    have h1 : Real.log x ≤ (Real.log x) ^ m := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ Real.log x) hm_pos
    linarith
  have hprod_lt : (2 : ℝ) ^ m * (Real.log x) ^ m < t ^ (2 * m) := by
    have hden_pos : 0 < (2 * (m : ℝ)) ^ (2 * m) := by positivity
    have hlog_pow_pos : 0 < (Real.log x) ^ m := by positivity
    rw [show t ^ (2 * m) = ((Real.log x) ^ m * (Real.log x) ^ m) / (2 * (m : ℝ)) ^ (2 * m) by
      dsimp only [t]; rw [div_pow, two_mul, pow_add], lt_div_iff₀ hden_pos]
    linarith [mul_lt_mul_of_pos_right hlog_pow_gt hlog_pow_pos]
  exact (not_lt_of_ge (Nat.cast_le.mpr hlt_nat.le))
    (lt_of_le_of_lt hpow_up (lt_trans (lt_of_lt_of_le hprod_lt ht_pow_le_x) hval_gt_x))

/-- No index shift `n ↦ natFloorMulLog (n + M)` satisfies `IsStrictPavlovGapGrowth d` for any
$d, M \in \mathbb{N}$. -/
theorem not_isStrictPavlovGapGrowth_natFloorMulLog_shift (d M : ℕ) :
    ¬ IsStrictPavlovGapGrowth d (fun n : ℕ ↦ natFloorMulLog (n + M)) :=
  fun h ↦ not_isPavlovGapGrowth_natFloorMulLog d
    (isPavlovGapGrowth_iff_exists_shift.mpr ⟨M, h⟩)

/-- Although `natFloorMulLog` ($\lfloor n \ln n \rfloor$) violates `IsPavlovGapGrowth d` for every
$d \in \mathbb{N}$, its zero-Banach-density range yields a minimal zero-entropy subshift
$X \subseteq (\mathrm{Fin}\,3)^{\mathbb{Z}}$ and $x_0 \in X$ whose Möbius correlation along
`natFloorMulLog` converges to $6 / \pi^2$, refuting sequential Sarnak disjointness. -/
theorem exists_minimal_zeroEntropy_subshift_moebius_natFloorMulLog_six_div_pi_sq :
    ∃ (X : Subshift (Fin 3) ℤ) (x₀ : X),
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 ∧
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) *
        subshiftOriginSignContinuousMap X
          ((Dynamics.subshiftShiftHomeomorph X ^ (natFloorMulLog n : ℤ)) x₀)) / (N : ℝ))
        atTop (𝓝 (6 / Real.pi ^ 2)) ∧
      ¬ Dynamics.SatisfiesSeqSarnakDisjointness (Dynamics.subshiftShiftHomeomorph X)
          natFloorMulLog :=
  exists_subshift_moebius_of_strictMonoOn_zero_density ⟨2, strictMonoOn_natFloorMulLog⟩
    upperBanachDensityNat_range_natFloorMulLog_eq_zero

/-! ### 5. Positive Asymptotic Density of $\mu^{-1}(\{1\})$ -/

private lemma not_two_dvd_of_odd {m : ℕ} (hm : Odd m) : ¬ 2 ∣ m := by
  obtain ⟨r, rfl⟩ := hm; rintro ⟨s, hs⟩; omega

private lemma card_sqfree_le_two_mul_card_odd_sqfree (M : ℕ) :
    ((Finset.Icc 1 M).filter (fun k ↦ ArithmeticFunction.moebius k ≠ 0)).card ≤
      2 * ((Finset.Icc 1 M).filter (fun m ↦ Odd m ∧ ArithmeticFunction.moebius m ≠ 0)).card := by
  let sqf : Finset ℕ := (Finset.Icc 1 M).filter (fun k ↦ ArithmeticFunction.moebius k ≠ 0)
  let oddSqf : Finset ℕ :=
    (Finset.Icc 1 M).filter (fun m ↦ Odd m ∧ ArithmeticFunction.moebius m ≠ 0)
  have hsub : sqf ⊆ oddSqf ∪ oddSqf.image (2 * ·) := fun k hk ↦ by
    obtain ⟨hk_icc, hk_mu⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_Icc] at hk_icc
    have hk_sf : Squarefree k := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hk_mu
    by_cases hodd : Odd k
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk_icc, hodd, hk_mu⟩)
    · obtain ⟨m, hm_eq⟩ := Nat.not_odd_iff_even.mp hodd
      have h2m : k = 2 * m := by omega
      subst h2m
      have hm_odd : Odd m := by
        by_contra hno; obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.mp hno
        have hu := Nat.isUnit_iff.mp (hk_sf 2 ⟨r, by ring⟩); omega
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm_odd,
          ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hk_sf.of_mul_right⟩, rfl⟩)
  calc sqf.card ≤ (oddSqf ∪ oddSqf.image (2 * ·)).card := Finset.card_le_card hsub
    _ ≤ oddSqf.card + (oddSqf.image (2 * ·)).card := Finset.card_union_le _ _
    _ ≤ oddSqf.card + oddSqf.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * oddSqf.card := (two_mul _).symm

private lemma card_odd_sqfree_le_card_moebius_eq_one (M : ℕ) :
    ((Finset.Icc 1 M).filter (fun m ↦ Odd m ∧ ArithmeticFunction.moebius m ≠ 0)).card ≤
      ((Finset.Icc 1 (2 * M)).filter (fun n ↦ ArithmeticFunction.moebius n = 1)).card := by
  let φ : ℕ → ℕ := fun m ↦ if ArithmeticFunction.moebius m = 1 then m else 2 * m
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro m hm
    obtain ⟨hm_icc, hm_odd, hm_mu⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
    rw [Finset.mem_Icc] at hm_icc; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    dsimp only [φ]; split_ifs with h1
    · exact ⟨⟨hm_icc.1, by omega⟩, h1⟩
    · have hm_neg1 := (ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp hm_mu).resolve_left h1
      have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_of_odd hm_odd)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two, hm_neg1]; norm_num
  · intro m₁ hm₁ m₂ hm₂ heq
    obtain ⟨-, hm₁_odd, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)
    obtain ⟨-, hm₂_odd, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)
    dsimp only [φ] at heq; split_ifs at heq with h1 h2 h2
    · exact heq
    · exact absurd ⟨m₂, heq⟩ (not_two_dvd_of_odd hm₁_odd)
    · exact absurd ⟨m₁, heq.symm⟩ (not_two_dvd_of_odd hm₂_odd)
    · omega

private lemma sum_moebius_sq_le_two_mul_card_moebius_eq_one (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 (N / 2), (ArithmeticFunction.moebius k : ℝ) ^ 2 ≤
      2 * (((Finset.Icc 1 N).filter (fun n ↦ ArithmeticFunction.moebius n = 1)).card : ℝ) := by
  have hsum_eq : ∑ k ∈ Finset.Icc 1 (N / 2), (ArithmeticFunction.moebius k : ℝ) ^ 2 =
      (((Finset.Icc 1 (N / 2)).filter (fun k ↦ ArithmeticFunction.moebius k ≠ 0)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases ArithmeticFunction.moebius_eq_or k with hk | hk | hk <;> simp [hk]
  have hsub : (Finset.Icc 1 (2 * (N / 2))).filter (fun n ↦ ArithmeticFunction.moebius n = 1) ⊆
      (Finset.Icc 1 N).filter (fun n ↦ ArithmeticFunction.moebius n = 1) :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.mul_div_le N 2))
  rw [hsum_eq]
  exact_mod_cast (card_sqfree_le_two_mul_card_odd_sqfree (N / 2)).trans
    (Nat.mul_le_mul_left 2
      ((card_odd_sqfree_le_card_moebius_eq_one (N / 2)).trans (Finset.card_le_card hsub)))

/-- For all sufficiently large $N \in \mathbb{N}$,
$\frac{1}{2 \pi^2} \le \frac{(1/2) \, |\{n \in [1, N] \mid \mu(n) = 1\}|}{N}$. -/
theorem eventually_le_half_card_moebius_eq_one_div :
    ∀ᶠ N : ℕ in atTop,
      1 / (2 * Real.pi ^ 2) ≤
        ((1 / 2 : ℝ) *
          (((Finset.Icc 1 N).filter (fun n ↦ ArithmeticFunction.moebius n = 1)).card : ℝ)) /
          (N : ℝ) := by
  have hsq_half : Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.Icc 1 (N / 2), (ArithmeticFunction.moebius k : ℝ) ^ 2) /
        ((N / 2 : ℕ) : ℝ))
      atTop (𝓝 (6 / Real.pi ^ 2)) :=
    ArithmeticFunction.tendsto_sum_moebius_sq_div.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)
  have hratio : Tendsto (fun N : ℕ ↦ ((N / 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2)) := by
    have herr : ∀ᶠ N : ℕ in atTop, ‖((N / 2 : ℕ) : ℝ) / (N : ℝ) - 1 / 2‖ ≤ 1 / (N : ℝ) := by
      refine (eventually_ge_atTop 1).mono fun N hN ↦ ?_
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hr1 : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 2
      have hr2 : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show N ≤ 2 * (N / 2) + 1 by omega)
      rw [Real.norm_eq_abs, abs_le]; constructor
      · have hlow : (1 / 2 : ℝ) - 1 / (N : ℝ) ≤ ((N / 2 : ℕ) : ℝ) / (N : ℝ) := by
          rw [le_div_iff₀ hN_pos]
          have hmul : ((1 / 2 : ℝ) - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) / 2 - 1 := by
            field_simp [hN_pos.ne']
          linarith
        linarith
      · have hup : ((N / 2 : ℕ) : ℝ) / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hN_pos two_pos]; linarith
        linarith [div_pos zero_lt_one hN_pos]
    simpa using (squeeze_zero_norm' herr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).add
      (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  have hprod := (hsq_half.const_mul (1 / 4 : ℝ)).mul hratio
  have hlim_gt : 1 / (2 * Real.pi ^ 2) < (1 / 4 : ℝ) * (6 / Real.pi ^ 2) * (1 / 2) := by
    have hpi2 : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    rw [show (1 / 4 : ℝ) * (6 / Real.pi ^ 2) * (1 / 2) = 3 / (4 * Real.pi ^ 2) by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine ((hprod.eventually (lt_mem_nhds hlim_gt)).and (eventually_ge_atTop 2)).mono
    fun N ⟨hgt, hN2⟩ ↦ ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2_pos : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (show 0 < N / 2 by omega)
  have hcancel : (1 / 4 : ℝ) *
      ((∑ k ∈ Finset.Icc 1 (N / 2), (ArithmeticFunction.moebius k : ℝ) ^ 2) / ((N / 2 : ℕ) : ℝ)) *
      (((N / 2 : ℕ) : ℝ) / (N : ℝ)) =
      ((1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 (N / 2), (ArithmeticFunction.moebius k : ℝ) ^ 2) /
        (N : ℝ) := by field_simp [hN_pos.ne', hN2_pos.ne']
  rw [hcancel] at hgt
  have hcard_le := sum_moebius_sq_le_two_mul_card_moebius_eq_one N
  exact hgt.le.trans (div_le_div_of_nonneg_right (by linarith) hN_pos.le)

/-- The weighted Cesàro ratios $\frac{(1/2) \, |\{n \in [1, N] \mid \mu(n) = 1\}|}{N}$ do not
converge to $0$ as $N \to \infty$. -/
theorem not_tendsto_half_card_moebius_eq_one_div_zero :
    ¬ Tendsto (fun N : ℕ ↦
        ((1 / 2 : ℝ) *
          (((Finset.Icc 1 N).filter (fun n ↦ ArithmeticFunction.moebius n = 1)).card : ℝ)) /
          (N : ℝ))
      atTop (𝓝 0) := fun htend ↦ by
  have hle := ge_of_tendsto htend eventually_le_half_card_moebius_eq_one_div
  have hpos : (0 : ℝ) < 1 / (2 * Real.pi ^ 2) := by positivity [Real.pi_pos]
  linarith

/-! ### 6. Obstruction to Simultaneous Topological Mixing and Distality -/

/-- **Baire-Category Proximal Pair Theorem**: on any nontrivial compact metric space $X$, every
continuous topologically mixing self-map $f : X \to X$ admits a pair of distinct points $x \neq y$
that are proximal under `(Flow.fromIter hf).toAddAction`. -/
theorem exists_ne_proximal_of_isTopologicallyMixing {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nontrivial X] {f : X → X} (hf : Continuous f) (hmix : Dynamics.IsTopologicallyMixing f) :
    ∃ x y : X, x ≠ y ∧ @AddAction.Proximal ℕ X _ (Flow.fromIter hf).toAddAction.toVAdd x y := by
  let _ : AddAction ℕ X := (Flow.fromIter hf).toAddAction
  let W : ℕ → Set (X × X) := fun k ↦
    ⋃ n : ℕ, {p : X × X | dist (f^[n] p.1) (f^[n] p.2) < 1 / ((k : ℝ) + 1)}
  have hW_open : ∀ k : ℕ, IsOpen (W k) := fun k ↦
    isOpen_iUnion fun n ↦
      isOpen_lt (((hf.iterate n).comp continuous_fst).dist ((hf.iterate n).comp continuous_snd))
        continuous_const
  have hW_dense : ∀ k : ℕ, Dense (W k) := fun k ↦ by
    rw [dense_iff_inter_open]
    rintro O hO ⟨⟨p₀, q₀⟩, hpq₀⟩
    obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hp₀, hq₀, hprod_sub⟩ := isOpen_prod_iff.mp hO p₀ q₀ hpq₀
    let r : ℝ := 1 / (2 * ((k : ℝ) + 1))
    have hr_pos : 0 < r := by positivity
    let B : Set X := Metric.ball p₀ r
    obtain ⟨N₁, hN₁⟩ := Dynamics.isTopologicallyMixing_iff_preimage.mp hmix U₁ B hU₁_open
      ⟨p₀, hp₀⟩ Metric.isOpen_ball ⟨p₀, Metric.mem_ball_self hr_pos⟩
    obtain ⟨N₂, hN₂⟩ := Dynamics.isTopologicallyMixing_iff_preimage.mp hmix U₂ B hU₂_open
      ⟨q₀, hq₀⟩ Metric.isOpen_ball ⟨p₀, Metric.mem_ball_self hr_pos⟩
    let n : ℕ := max N₁ N₂
    obtain ⟨x, hxU₁, hxB⟩ := hN₁ n (le_max_left N₁ N₂)
    obtain ⟨y, hyU₂, hyB⟩ := hN₂ n (le_max_right N₁ N₂)
    rw [Set.mem_preimage, Metric.mem_ball] at hxB hyB
    refine ⟨(x, y), hprod_sub ⟨hxU₁, hyU₂⟩, Set.mem_iUnion.mpr ⟨n, ?_⟩⟩
    rw [Set.mem_ofPred_eq]
    have hsum_r : r + r = 1 / ((k : ℝ) + 1) := by
      dsimp only [r]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk1]; ring
    calc dist (f^[n] x) (f^[n] y)
        ≤ dist (f^[n] x) p₀ + dist p₀ (f^[n] y) := dist_triangle _ _ _
      _ = dist (f^[n] x) p₀ + dist (f^[n] y) p₀ := by rw [dist_comm p₀]
      _ < r + r := add_lt_add hxB hyB
      _ = 1 / ((k : ℝ) + 1) := hsum_r
  have hG_dense : Dense (⋂ k : ℕ, W k) := dense_iInter_of_isOpen_nat hW_open hW_dense
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  let δ : ℝ := dist a b / 2
  have hδ_pos : 0 < δ := half_pos (dist_pos.mpr hab)
  obtain ⟨⟨x, y⟩, ⟨hx_ball, hy_ball⟩, hxy_W⟩ := dense_iff_inter_open.mp hG_dense
    (Metric.ball a δ ×ˢ Metric.ball b δ) (Metric.isOpen_ball.prod Metric.isOpen_ball)
    ⟨(a, b), Metric.mem_ball_self hδ_pos, Metric.mem_ball_self hδ_pos⟩
  rw [Metric.mem_ball] at hx_ball hy_ball
  have hxy_ne : x ≠ y := by
    rintro rfl
    have htri : dist a b ≤ dist x a + dist x b := by rw [dist_comm x a]; exact dist_triangle a x b
    dsimp only [δ] at hx_ball hy_ball; linarith
  refine ⟨x, y, hxy_ne, AddAction.proximal_iff_forall_pos_exists_dist_lt.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hxy_W k)
  exact ⟨n, lt_trans hn hk⟩

/-- On any nontrivial compact metric space $X$, no continuous topologically mixing self-map
$f : X \to X$ generates a distal $\mathbb{N}$-action. -/
theorem not_isDistal_nat_of_isTopologicallyMixing {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nontrivial X] {f : X → X} (hf : Continuous f) (hmix : Dynamics.IsTopologicallyMixing f) :
    ¬ @AddAction.IsDistal ℕ X _ (Flow.fromIter hf).toAddAction.toVAdd := by
  let _ : AddAction ℕ X := (Flow.fromIter hf).toAddAction
  intro hdist
  obtain ⟨x, y, hne, hprox⟩ := exists_ne_proximal_of_isTopologicallyMixing hf hmix
  exact hne (hdist.eq_of_proximal hprox)

/-- Metric $\delta$-separation formulation: on any nontrivial compact metric space $X$, no
continuous topologically mixing self-map $f : X \to X$ keeps every pair of distinct forward orbits
bounded away from $0$. -/
theorem not_forall_ne_exists_pos_forall_le_dist_of_isTopologicallyMixing {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nontrivial X] {f : X → X} (hf : Continuous f)
    (hmix : Dynamics.IsTopologicallyMixing f) :
    ¬ ∀ ⦃x y : X⦄, x ≠ y → ∃ δ > 0, ∀ n : ℕ, δ ≤ dist (f^[n] x) (f^[n] y) := by
  intro hsep
  refine not_isDistal_nat_of_isTopologicallyMixing hf hmix ?_
  let _ : AddAction ℕ X := (Flow.fromIter hf).toAddAction
  rw [AddAction.isDistal_iff_forall_ne_exists_pos_forall_le_dist]
  exact fun x y hxy ↦ hsep hxy

/-- On any nontrivial compact metric space $X$, no topologically mixing homeomorphism
$T : X \simeq_t X$ generates a distal $\mathbb{Z}$-action. -/
theorem not_isDistal_int_of_isTopologicallyMixing {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nontrivial X] {T : X ≃ₜ X} (hmix : Dynamics.IsTopologicallyMixing ⇑T) :
    ¬ @AddAction.IsDistal ℤ X _ T.flow.toAddAction.toVAdd := by
  let _ : AddAction ℤ X := T.flow.toAddAction
  intro hdist
  obtain ⟨x, y, hne, hprox_nat⟩ := exists_ne_proximal_of_isTopologicallyMixing T.continuous hmix
  have hprox_int : @AddAction.Proximal ℤ X _ T.flow.toAddAction.toVAdd x y := by
    rw [@AddAction.proximal_iff_forall_pos_exists_dist_lt ℤ X _ T.flow.toAddAction.toVAdd]
    intro ε hε
    obtain ⟨n, hn⟩ := (@AddAction.proximal_iff_forall_pos_exists_dist_lt ℕ X _
      (Flow.fromIter T.continuous).toAddAction.toVAdd).mp hprox_nat ε hε
    refine ⟨(n : ℤ), ?_⟩
    have hiter : ∀ z : X, (n : ℤ) +ᵥ z = (⇑T)^[n] z :=
      fun z ↦ Dynamics.homeomorph_zpow_natCast_eq_iterate T n z
    rw [hiter x, hiter y]; exact hn
  exact hne (hdist.eq_of_proximal hprox_int)

/-- **Toral Mixing vs. Distality Obstruction (Continuous Self-Maps)**: for every
$d \in \mathbb{N}$, there does not exist a continuous self-map $S$ of
`UnitAddTorus (Fin (2 * d + 4))` that is simultaneously topologically mixing and distal. -/
theorem not_exists_continuous_mixing_and_distal_unitAddTorus (d : ℕ) :
    ¬ ∃ S : C(UnitAddTorus (Fin (2 * d + 4)), UnitAddTorus (Fin (2 * d + 4))),
      Dynamics.IsTopologicallyMixing ⇑S ∧
      @AddAction.IsDistal ℕ (UnitAddTorus (Fin (2 * d + 4))) _
        (Flow.fromIter S.continuous).toAddAction.toVAdd := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have _ : Nonempty (Fin (2 * d + 4)) := ⟨⟨0, by omega⟩⟩
  rintro ⟨S, hmix, hdist⟩
  exact not_isDistal_nat_of_isTopologicallyMixing S.continuous hmix hdist

/-- **Toral Mixing vs. Distality Obstruction (Homeomorphisms)**: for every $d \in \mathbb{N}$,
there does not exist a homeomorphism $S$ of `UnitAddTorus (Fin (2 * d + 4))` that is simultaneously
topologically mixing and distal. -/
theorem not_exists_homeomorph_mixing_and_distal_unitAddTorus (d : ℕ) :
    ¬ ∃ S : UnitAddTorus (Fin (2 * d + 4)) ≃ₜ UnitAddTorus (Fin (2 * d + 4)),
      Dynamics.IsTopologicallyMixing ⇑S ∧
      @AddAction.IsDistal ℤ (UnitAddTorus (Fin (2 * d + 4))) _ S.flow.toAddAction.toVAdd := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have _ : Nonempty (Fin (2 * d + 4)) := ⟨⟨0, by omega⟩⟩
  rintro ⟨S, hmix, hdist⟩
  exact not_isDistal_int_of_isTopologicallyMixing hmix hdist

end Papers.arxiv_2308_08013

end
