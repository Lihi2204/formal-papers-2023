module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carter Hinsley, James Scully,
Andrey L. Shilnikov, "Bifurcation structure of interval maps with orbits homoclinic to a
saddle-focus", arXiv:2307.14518 (v1), https://arxiv.org/abs/2307.14518v1. Original paper
copyright (c) 2023 Carter Hinsley, James Scully, Andrey L. Shilnikov, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2307_14518.HomoclinicCoding
public import Papers.arxiv_2307_14518.InvariantWindows

/-!
# Symbolic Constancy and Homoclinic Exclusion in Purple Stability Windows

Cross-section synthesis connecting the zero-truncating symbolic excursion invariants of Section II
(`Papers.arxiv_2307_14518.IsHomoclinicOrbit`, `Papers.arxiv_2307_14518.symbolicSequence`,
`Papers.arxiv_2307_14518.parameterCodeK`) with the purple contraction window
$\gamma_p(\rho, \omega)$ of Section III (`Papers.arxiv_2307_14518.gammaP`) and the normalized
Lempel–Ziv complexity functional (`Papers.arxiv_2307_14518.normalizedLzComplexity`) in Carter
Hinsley, James Scully, and Andrey L. Shilnikov, *Bifurcation structure of interval maps with orbits
homoclinic to a saddle-focus* (`arXiv:2307.14518v1`):

1. **Absence of homoclinic interference
   (`Papers.arxiv_2307_14518.not_isHomoclinicOrbit_of_lt_gammaP`)**: for $\rho > 1$, $\omega > 0$,
   and $0 < |\mu| < \gamma_p(\rho, \omega)$, no forward iterate of $x_1 = \mu$ vanishes, so no
   homoclinic orbit of any order $n$ occurs.
2. **Local symbolic constancy and dyadic parameter evaluation for $\mu > 0$
   (`Papers.arxiv_2307_14518.symbolicSequence_and_parameterCodeK_of_pos_lt_gammaP`)**: for
   $0 < \mu < \gamma_p(\rho, \omega)$, the zero-truncating excursion word equals `replicate N true`
   independently of $(\mu, \rho, \omega, \phi)$ inside the window, its dyadic parameter embedding
   equals $1 - 2^{-N}$, and its normalized Lempel–Ziv complexity converges to $0$ as $N \to \infty$.
3. **Alternating excursion word and vanishing Lempel–Ziv complexity for $\mu < 0$
   (`Papers.arxiv_2307_14518.tendsto_normalizedLzComplexity_symbolicSequence_of_neg_lt_gammaP`)**:
   for $\mu < 0$ with $|\mu| < \gamma_p(\rho, \omega)$, the zero-truncating excursion word is
   non-terminating and eventually period-$2$, so its normalized Lempel–Ziv complexity converges to
   $0$ as $N \to \infty$.

## Main declarations

- `Papers.arxiv_2307_14518.separatrixIter_ne_zero_of_lt_gammaP`,
  `Papers.arxiv_2307_14518.not_isHomoclinicOrbit_of_lt_gammaP`: nonvanishing of all separatrix
  iterates and exclusion of homoclinic orbits of every order inside the purple stability window
  $0 < |\mu| < \gamma_p(\rho, \omega)$.
- `Papers.arxiv_2307_14518.symbolicSequence_eq_replicate_of_pos_lt_gammaP`,
  `Papers.arxiv_2307_14518.parameterCodeK_eq_of_pos_lt_gammaP`,
  `Papers.arxiv_2307_14518.symbolicSequence_and_parameterCodeK_of_pos_lt_gammaP`: local symbolic
  constancy, closed-form dyadic invariant $K(\rho, \mu) = 1 - 2^{-N}$, and vanishing normalized
  Lempel–Ziv complexity on `symbolicSequence` for $0 < \mu < \gamma_p(\rho, \omega)$.
- `Papers.arxiv_2307_14518.tendsto_normalizedLzComplexity_symbolicSequence_of_neg_lt_gammaP`:
  vanishing normalized Lempel–Ziv complexity on `symbolicSequence` for $\mu < 0$ with
  $|\mu| < \gamma_p(\rho, \omega)$.

## Source correspondence

Corresponds to `sharkovsky_submission.tex` (`arXiv:2307.14518v1`):
- Abstract, line 40 (sufficient conditions for stability and local symbolic constancy of the map):
  `symbolicSequence_eq_replicate_of_pos_lt_gammaP`,
  `symbolicSequence_and_parameterCodeK_of_pos_lt_gammaP`.
- Section III.A, lines 309, 349–355 (stability in the absence of homoclinic interference inside
  $\gamma_p$): `separatrixIter_ne_zero_of_lt_gammaP`, `not_isHomoclinicOrbit_of_lt_gammaP`.
- Section III.B, line 387 (minimal Lempel–Ziv complexity inside the purple curve $\gamma_p$ for
  both $\mu > 0$ fixed-point convergence and $\mu < 0$ period-$2$ convergence):
  `symbolicSequence_and_parameterCodeK_of_pos_lt_gammaP`,
  `tendsto_normalizedLzComplexity_symbolicSequence_of_neg_lt_gammaP`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14518

open Filter Set
open scoped Topology

/-- Inside the purple contraction window ($1 < \rho$, $\omega > 0$,
$0 < |\mu| < \gamma_p(\rho, \omega)$), every separatrix iterate $f^{[k]}(\mu)$ is nonzero. -/
theorem separatrixIter_ne_zero_of_lt_gammaP {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ0 : μ ≠ 0) (hμp : |μ| < gammaP ρ ω) (k : ℕ) :
    separatrixIter μ ρ ω φ k ≠ 0 := by
  rw [separatrixIter_def]
  rcases lt_or_gt_of_ne hμ0 with hneg | hpos
  · obtain ⟨_, _, _, _, _, heven_odd, _, _, _⟩ :=
      tendsto_even_odd_iterate_mu_of_neg_lt_gammaP (φ := φ) hρ hω hneg hμp
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hk : (saddleFocusMap μ ρ ω φ)^[m + m] μ < 0 := by
        simpa [two_mul] using (heven_odd m).1
      exact hk.ne
    · exact (heven_odd m).2.ne'
  · rw [abs_of_pos hpos] at hμp
    obtain ⟨_, _, _, _, hpos_it, _, _, _, _, _, _⟩ :=
      tendsto_iterate_mu_of_pos_lt_gammaP (φ := φ) hρ hω hpos hμp
    exact (hpos_it k).1.ne'

/-- Inside the purple contraction window ($1 < \rho$, $\omega > 0$,
$0 < |\mu| < \gamma_p(\rho, \omega)$), no homoclinic orbit of any degree $n$ exists. -/
theorem not_isHomoclinicOrbit_of_lt_gammaP {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ0 : μ ≠ 0) (hμp : |μ| < gammaP ρ ω) (n : ℕ) :
    ¬ IsHomoclinicOrbit μ ρ ω φ n := by
  intro hhomo
  rw [isHomoclinicOrbit_iff] at hhomo
  exact separatrixIter_ne_zero_of_lt_gammaP hρ hω hμ0 hμp (n - 1) hhomo.2.2.2

/-- Local symbolic constancy for $\mu > 0$ inside the purple stability window: for all $N$, the
zero-truncating excursion word `symbolicSequence μ ρ ω φ N` equals `List.replicate N true`
independently of $(\mu, \rho, \omega, \phi)$ within the window. -/
theorem symbolicSequence_eq_replicate_of_pos_lt_gammaP {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ : 0 < μ) (hμp : μ < gammaP ρ ω) (N : ℕ) :
    symbolicSequence μ ρ ω φ N = List.replicate N true := by
  have hμp_abs : |μ| < gammaP ρ ω := by rwa [abs_of_pos hμ]
  rw [symbolicSequence_eq_prefixWord_of_forall_ne_zero
    (fun k _ ↦ separatrixIter_ne_zero_of_lt_gammaP hρ hω hμ.ne' hμp_abs k)]
  obtain ⟨_, _, _, _, _, _, _, hsign, _, _, _⟩ :=
    tendsto_iterate_mu_of_pos_lt_gammaP (φ := φ) hρ hω hμ hμp
  have hstream : symbolicStream μ ρ ω φ = fun _ ↦ true := by
    funext k
    cases k with
    | zero => simp
    | succ m =>
      rw [symbolicStream_succ, separatrixIter_def, hsign m, Real.sign_of_pos hμ]
      simp
  rw [hstream, prefixWord_const]

/-- Closed-form dyadic parameter invariant $K(\rho, \mu) = 1 - 2^{-N}$ throughout the positive
purple stability window $0 < \mu < \gamma_p(\rho, \omega)$. -/
theorem parameterCodeK_eq_of_pos_lt_gammaP {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ : 0 < μ) (hμp : μ < gammaP ρ ω) (N : ℕ) :
    parameterCodeK μ ρ ω φ N = 1 - 1 / (2 : ℝ) ^ N := by
  rw [parameterCodeK_apply, symbolicSequence_eq_replicate_of_pos_lt_gammaP hρ hω hμ hμp N,
    dyadicEmbedding_replicate_true]

/-- Combined symbolic constancy, dyadic code identity, and vanishing normalized Lempel–Ziv
complexity on `symbolicSequence` for $0 < \mu < \gamma_p(\rho, \omega)$. -/
theorem symbolicSequence_and_parameterCodeK_of_pos_lt_gammaP {μ ρ ω φ : ℝ} (hρ : 1 < ρ)
    (hω : 0 < ω) (hμ : 0 < μ) (hμp : μ < gammaP ρ ω) :
    (∀ N : ℕ, symbolicSequence μ ρ ω φ N = List.replicate N true) ∧
    (∀ N : ℕ, parameterCodeK μ ρ ω φ N = 1 - 1 / (2 : ℝ) ^ N) ∧
    Tendsto (fun N ↦ normalizedLzComplexity (symbolicSequence μ ρ ω φ N)) atTop (𝓝 0) := by
  refine ⟨symbolicSequence_eq_replicate_of_pos_lt_gammaP hρ hω hμ hμp,
    parameterCodeK_eq_of_pos_lt_gammaP hρ hω hμ hμp, ?_⟩
  exact (tendsto_normalizedLzComplexity_replicate true).congr fun N ↦ by
    rw [symbolicSequence_eq_replicate_of_pos_lt_gammaP hρ hω hμ hμp N]

/-- Vanishing normalized Lempel–Ziv complexity of the zero-truncating excursion word
`symbolicSequence` for $\mu < 0$ inside the purple stability window
$|\mu| < \gamma_p(\rho, \omega)$. -/
theorem tendsto_normalizedLzComplexity_symbolicSequence_of_neg_lt_gammaP {μ ρ ω φ : ℝ}
    (hρ : 1 < ρ) (hω : 0 < ω) (hμ : μ < 0) (hμp : |μ| < gammaP ρ ω) :
    Tendsto (fun N ↦ normalizedLzComplexity (symbolicSequence μ ρ ω φ N)) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, heven_odd, _, _, _⟩ :=
    tendsto_even_odd_iterate_mu_of_neg_lt_gammaP (φ := φ) hρ hω hμ hμp
  have hper : ∀ n ≥ 1, symbolicStream μ ρ ω φ (n + 2) = symbolicStream μ ρ ω φ n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hstep : m + 1 + 2 = (m + 2) + 1 := by omega
    rw [hstep, symbolicStream_succ, symbolicStream_succ, separatrixIter_def, separatrixIter_def]
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h1 : (saddleFocusMap μ ρ ω φ)^[j + j + 2] μ < 0 := by
        simpa [two_mul, mul_add] using (heven_odd (j + 1)).1
      have h0 : (saddleFocusMap μ ρ ω φ)^[j + j] μ < 0 := by
        simpa [two_mul] using (heven_odd j).1
      rw [Real.sign_of_neg h1, Real.sign_of_neg h0]
    · have h1 : 0 < (saddleFocusMap μ ρ ω φ)^[2 * j + 1 + 2] μ := by
        simpa [mul_add, add_assoc] using (heven_odd (j + 1)).2
      have h0 : 0 < (saddleFocusMap μ ρ ω φ)^[2 * j + 1] μ := (heven_odd j).2
      rw [Real.sign_of_pos h1, Real.sign_of_pos h0]
  have hlim := tendsto_normalizedLzComplexity_eventually_period_two
    (s := symbolicStream μ ρ ω φ) ⟨1, hper⟩
  exact hlim.congr fun N ↦ by
    rw [symbolicSequence_eq_prefixWord_of_forall_ne_zero
      (fun k _ ↦ separatrixIter_ne_zero_of_lt_gammaP hρ hω hμ.ne hμp k)]

end Papers.arxiv_2307_14518
end
