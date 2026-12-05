module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Aguiar, Pedro Soares, "The
   Bifurcation Coalescence Problem for Feedforward Coalescence Networks", arXiv:2311.13506,
   https://arxiv.org/abs/2311.13506. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2311_13506.BifurcationShared
public import Papers.arxiv_2311_13506.Defs
public import Papers.arxiv_2311_13506.ExamplesFold
public import Papers.arxiv_2311_13506.ExamplesNet6Setup
public import Papers.arxiv_2311_13506.ExamplesShared
public import Papers.arxiv_2311_13506.ExamplesSpectrum
public import Papers.arxiv_2311_13506.LyapunovSchmidtTail

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Concrete Shared-Eigenvalue Example: Network 6 (`11 + 1` Branches)

Formalization of the `11 + 1` branches and errata counterexamples in Example `\label{ex:Fig_6}`
(`main.tex:1985–2023`, Network 6 of Aguiar–Dias–Golubitsky–Leite) in Section 3.2 of Aguiar and
Soares (`arXiv:2311.13506v1`), proved under standard Lean axioms.

## Main declarations

- `exists_net6_eleven_plus_one_branches`: proves that every generic `N`-admissible diffusive system
  on `coalesceMatrix net6W1 net6W2` (`g_x + 3 h₁ = 0`) admits the trivial equilibrium branch `0` and
  `11` pairwise distinct bifurcation branches (`4` one-sided `√|λ|`-rate pitchfork arms extending
  `c₀, c₁` and `7` two-sided linear-rate branches extending `c₁, c₂, c₃`).
- `net6_psi_ylam_zero_for_bu`, `net6_pitchfork_counterexample`: verifies the three errata in
  `main.tex:1991–1993, 1999, 2022`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Section 3.2):
- Example `\label{ex:Fig_6}` (L1985–2023): `exists_net6_eleven_plus_one_branches`,
  `net6_psi_ylam_zero_for_bu`, `net6_pitchfork_counterexample`.

## Formalization Notes

1. `main.tex:1991–1993` states `ψ_{yλ} ≠ 0` for all four `N₁` branches; along `c₂` and `c₃`
   (`b_c = b_u`), `b_u'(0) = 2(g_{xλ} + 3 h_{1λ}) / (g_{xx} + 3 h_{11})` makes `ψ_{yλ}(0, 0) = 0`
   identically (`net6_psi_ylam_zero_for_bu`). The three extensions of each of `c₂, c₃` still exist
   explicitly via the synchronized and swapped-core linear branches (`O(|λ|)`).
2. `main.tex:1999` reverses the sign of all six quadratic terms in `ψ_{yyy}(0, 0)` (see also
   `ExamplesNet6Setup.lean`), witnessed on `g(x, λ) = (-3 + λ) x + x²/2`, `h(u, v, λ) = u - v`
   by `net6_pitchfork_counterexample`.
3. `main.tex:2022` states that all bifurcation branches have a square-root growth rate, whereas `7`
   of the `11` branches have linear `O(|λ|)` growth rate (`exists_net6_eleven_plus_one_branches`,
   `net6_pitchfork_counterexample`).
-/

public section

namespace Papers.arxiv_2311_13506

open Matrix Finset Filter Set Polynomial
open scoped Topology ContDiff

/-! ### The `11 + 1` Branches of Network 6 and Errata Counterexamples (`L1985–2023`) -/

section Net6Main

private lemma fin5_cases (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i; decide

private lemma fin11_cases (i : Fin 11) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by
  revert i; decide

private lemma fin11_ge4_cases {k : Fin 11} (hk : 4 ≤ (k : ℕ)) :
    k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
  revert k hk; decide

private lemma fin11_same_grp_cases {grp : Fin 11 → Fin 4}
    (hg : grp = fun | 0 | 1 => 0 | 2 | 3 | 4 => 1 | 5 | 6 | 7 => 2 | 8 | 9 | 10 => 3)
    {i j : Fin 11} (hij : i ≠ j) (h : grp i = grp j) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨
    (i = 4 ∧ j = 2) ∨ (i = 4 ∧ j = 3) ∨
    (i = 5 ∧ j = 6) ∨ (i = 5 ∧ j = 7) ∨ (i = 6 ∧ j = 5) ∨ (i = 6 ∧ j = 7) ∨
    (i = 7 ∧ j = 5) ∨ (i = 7 ∧ j = 6) ∨
    (i = 8 ∧ j = 9) ∨ (i = 8 ∧ j = 10) ∨ (i = 9 ∧ j = 8) ∨ (i = 9 ∧ j = 10) ∨
    (i = 10 ∧ j = 8) ∨ (i = 10 ∧ j = 9) := by
  subst hg; revert i j hij h; decide

/-- Helper: restricting a `C¹` equilibrium branch on `D₁` to any `IsBranchDomain D₂` with
`D₂ ⊆ D₁` and nonvanishing away from `0` yields an `IsBifurcationBranch` on `D₂`. -/
private lemma isBifurcationBranch_mono_of_ne_zero {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    {D₁ D₂ : Set ℝ} {B : ℝ → Fin n → ℝ}
    (hB : IsEquilibriumBranch (admissibleSystem W g h) D₁ B)
    (hD₂ : IsBranchDomain D₂) (hsub : D₂ ⊆ D₁)
    (hne : ∀ lam ∈ D₂, lam ≠ 0 → B lam ≠ 0) :
    IsBifurcationBranch (admissibleSystem W g h) D₂ B :=
  ⟨⟨hD₂, hB.2.1, hB.2.2.1.mono hsub, fun lam hlam ↦ hB.2.2.2 lam (hsub hlam)⟩,
    frequently_ne_zero_nhdsWithin_of_isBranchDomain hD₂ hne⟩

/-- Network 6 (`\label{ex:Fig_6}`, `L1985–2023`): every generic `N`-admissible diffusive system
on `coalesceMatrix net6W1 net6W2` with `g_x + 3 h₁ = 0` (`h₁ ≠ 0`, `g_{xx} + 3 h_{11} ≠ 0`,
`g_{xλ} + 3 h_{1λ} ≠ 0`, and nonvanishing true `ψ_{yyy}(0, 0) ≠ 0`) admits the trivial
equilibrium branch `0` and `11` pairwise distinct bifurcation branches:
- `B 0, B 1` extending the trivial `N₁` branch `0`, and `B 2, B 3` extending `c₁ = (b_u, b_u, b_w)`,
  all `4` defined on the one-sided domain `D₂` (`[0, δ)` or `(-δ, 0]`) with `√|λ|` growth rate in
  tail cells `3, 4`;
- `B 4` extending `c₁`, `B 5, B 6, B 7` extending `c₂ = (b_w, b_u, b_u)`, and `B 8, B 9, B 10`
  extending `c₃ = (b_u, b_w, b_u)`, all `7` existing on the full two-sided interval `(-δ, δ)` with
  linear `|λ|` growth rate in every cell `0..4`. -/
theorem exists_net6_eleven_plus_one_branches {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 4 g (0, 0)) (hh : ContDiffAt ℝ 4 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + 3 * deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hh1 : deriv (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
      3 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0)
    (hpsi3_num :
      2 * fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (0, 0) (1, 0) (1, 0) (1, 0) *
          deriv (fun u ↦ h (u, 0, 0)) 0 +
        6 * deriv (fun u ↦ h (u, 0, 0)) 0 *
          fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0) (1, 0, 0) (1, 0, 0) (1, 0, 0) +
        12 * deriv (fun u ↦ h (u, 0, 0)) 0 *
          fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0) (1, 0, 0) (0, 1, 0) (0, 1, 0) +
        3 * iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 ^ 2 +
        12 * iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 -
        6 * iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 *
          fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) +
        9 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ^ 2 -
        30 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 *
          fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) -
        24 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) ^ 2 ≠ 0) :
    ∃ (δ : ℝ) (D₂ : Set ℝ) (B : Fin 11 → ℝ → Fin 5 → ℝ),
      0 < δ ∧
      (D₂ = Set.Ico 0 δ ∨ D₂ = Set.Ioc (-δ) 0) ∧
      IsEquilibriumBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h) D₂ (fun _ ↦ 0) ∧
      (∀ k : Fin 11,
        IsBifurcationBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h) D₂ (B k)) ∧
      (∀ k : Fin 11, 4 ≤ (k : ℕ) →
        IsBifurcationBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h)
          (Set.Ioo (-δ) δ) (B k)) ∧
      (∀ i j : Fin 11, i ≠ j → ∀ lam ∈ D₂ \ {0}, B i lam ≠ B j lam) ∧
      (∀ k : Fin 11, ∀ lam ∈ D₂ \ {0}, B k lam ≠ 0) ∧
      (∀ k : Fin 11, (k : ℕ) < 4 → ∀ d : Fin 2, ∃ c > (0 : ℝ),
        Tendsto (fun lam ↦ |B k lam (Fin.natAdd 3 d)| / Real.sqrt |lam|)
          (𝓝[D₂ \ {0}] 0) (𝓝 c)) ∧
      (∀ k : Fin 11, 4 ≤ (k : ℕ) → ∀ cell : Fin 5, ∃ c > (0 : ℝ),
        Tendsto (fun lam ↦ |B k lam cell| / |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c)) := by
  obtain ⟨δ₁, b_u, b_w, hδ₁, hbu_cd, hbw_cd, hbu0, hbw0, hbu_der, hbw_der, hbu_ne, hbw_ne,
      hb_pt_ne, hg0_on, hb_eq⟩ :=
    exists_twoCell_core_branches (k := 3) (by decide) hdiff hg hh hg0 hcond hh1 hxx hxlam
  have hg3 : ContDiffAt ℝ 3 g (0, 0) := hg.of_le (by norm_num)
  have hh3 : ContDiffAt ℝ 3 h (0, 0, 0) := hh.of_le (by norm_num)
  have hg_d := hg3.differentiableAt (by norm_num)
  have hh_d := hh3.differentiableAt (by norm_num)
  have hcond_f : fderiv ℝ g (0, 0) (1, 0) + 3 * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0 := by
    rw [← deriv_g_eq_fderiv hg_d, ← deriv_h_eq_fderiv hh_d]; exact hcond
  have hh1_f : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0 := by
    rw [← deriv_h_eq_fderiv hh_d]; exact hh1
  have hIoo₁ : Set.Ioo (-δ₁) δ₁ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ₁) hδ₁
  have hbu_at : ContDiffAt ℝ 3 b_u 0 := hbu_cd.contDiffAt hIoo₁
  have hbw_at : ContDiffAt ℝ 3 b_w 0 := hbw_cd.contDiffAt hIoo₁
  let b₀ : ℝ → ℝ := fun _ ↦ 0
  have hb₀_cd : ContDiffAt ℝ 3 b₀ 0 := contDiffAt_const
  have hc0_eq : IsEquilibriumBranch (admissibleSystem net6W1 g h) (Set.Ioo (-δ₁) δ₁)
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) 0 (b₀ lam)) := by
    have hsnoc : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) (0 : ℝ) = 0 := by
      ext i; fin_cases i <;> rfl
    refine ⟨.Ioo hδ₁, hsnoc, (by dsimp only [b₀]; exact continuousOn_const), fun lam hlam ↦ ?_⟩
    change admissibleSystem net6W1 g h (Fin.snoc (0 : Fin 2 → ℝ) (0 : ℝ), lam) = 0
    rw [hsnoc]; ext i; fin_cases i <;>
      simp [admissibleSystem_apply, hg0_on lam hlam, hdiff 0 lam]
  have hc1_eq : IsEquilibriumBranch (admissibleSystem net6W1 g h) (Set.Ioo (-δ₁) δ₁)
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) ![b_u lam, b_u lam] (b_w lam)) := by
    refine ⟨.Ioo hδ₁, ?_, continuousOn_pi.mpr fun i ↦ ?_, fun lam hlam ↦ ?_⟩
    · ext i; fin_cases i <;> simp [hbu0, hbw0]
    · fin_cases i <;> [exact hbu_cd.continuousOn; exact hbu_cd.continuousOn;
        exact hbw_cd.continuousOn]
    · ext i; fin_cases i <;>
        [simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ lam, (hb_eq lam hlam).1];
         simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ lam, (hb_eq lam hlam).1];
         (simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ lam]
          linarith [(hb_eq lam hlam).2])]
  have hc1_bif : IsBifurcationBranch (admissibleSystem net6W1 g h) (Set.Ioo (-δ₁) δ₁)
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) ![b_u lam, b_u lam] (b_w lam)) :=
    ⟨hc1_eq, frequently_ne_zero_nhdsWithin_of_isBranchDomain (.Ioo hδ₁) fun lam hlam hne h0 ↦
      (hb_pt_ne lam hlam hne).1 (by simpa using congrFun h0 0)⟩
  have hc2_eq : IsEquilibriumBranch (admissibleSystem net6W1 g h) (Set.Ioo (-δ₁) δ₁)
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) ![b_w lam, b_u lam] (b_u lam)) := by
    refine ⟨.Ioo hδ₁, ?_, continuousOn_pi.mpr fun i ↦ ?_, fun lam hlam ↦ ?_⟩
    · ext i; fin_cases i <;> simp [hbu0, hbw0]
    · fin_cases i <;> [exact hbw_cd.continuousOn; exact hbu_cd.continuousOn;
        exact hbu_cd.continuousOn]
    · ext i; fin_cases i <;>
        [(simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ lam]
          linarith [(hb_eq lam hlam).2]);
         simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ lam, (hb_eq lam hlam).1];
         simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ lam, (hb_eq lam hlam).1]]
  have hc3_eq : IsEquilibriumBranch (admissibleSystem net6W1 g h) (Set.Ioo (-δ₁) δ₁)
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) ![b_u lam, b_w lam] (b_u lam)) := by
    refine ⟨.Ioo hδ₁, ?_, continuousOn_pi.mpr fun i ↦ ?_, fun lam hlam ↦ ?_⟩
    · ext i; fin_cases i <;> simp [hbu0, hbw0]
    · fin_cases i <;> [exact hbu_cd.continuousOn; exact hbw_cd.continuousOn;
        exact hbu_cd.continuousOn]
    · ext i; fin_cases i <;>
        [simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ lam, (hb_eq lam hlam).1];
         (simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ lam]
          linarith [(hb_eq lam hlam).2]);
         simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ lam, (hb_eq lam hlam).1]]
  have hjet0 := net6_psi_jets_and_triv (b_c := b₀) hdiff hg3 hh3 hg0 hb₀_cd rfl hcond_f hh1_f
  have hjet1 := net6_psi_jets_and_triv hdiff hg3 hh3 hg0 hbw_at hbw0 hcond_f hh1_f
  have hjet2 := net6_psi_jets_and_triv hdiff hg3 hh3 hg0 hbu_at hbu0 hcond_f hh1_f
  obtain ⟨s₀, -, -, -, -, hs₀_W⟩ := hjet0.2.2.1
  obtain ⟨s₁, hs₁_cd, hs₁0, hs₁_der, hs₁_ev, hs₁_W⟩ := hjet1.2.2.1
  obtain ⟨s₂, hs₂_cd, hs₂0, hs₂_der, hs₂_ev, _⟩ := hjet2.2.2.1
  have hψ0_ylam : deriv (fun lam ↦ deriv (fun y ↦
      tailReducedPsi 3 net6W2 g h b₀ 3 net6V net6V (by decide) hg3 hh3 hdiff hb₀_cd rfl
        hcond_f hh1_f rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
        net6V_transpose_mulVec (lam, y)) 0) 0 =
      deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 := by
    have h0' := hjet0.2.2.2.1
    rw [deriv_const (0 : ℝ) (0 : ℝ), mul_zero, zero_mul, sub_zero] at h0'
    exact h0'
  have hψ1_ylam : deriv (fun lam ↦ deriv (fun y ↦
      tailReducedPsi 3 net6W2 g h b_w 3 net6V net6V (by decide) hg3 hh3 hdiff hbw_at hbw0
        hcond_f hh1_f rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
        net6V_transpose_mulVec (lam, y)) 0) 0 =
      3 * (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) := by
    rw [hjet1.2.2.2.1, hbw_der, hbu_der]
    have hden : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
        3 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0 := hxx
    field_simp [hden]; ring
  have hψ0_yyy_ne : iteratedDeriv 3 (fun y ↦
      tailReducedPsi 3 net6W2 g h b₀ 3 net6V net6V (by decide) hg3 hh3 hdiff hb₀_cd rfl
        hcond_f hh1_f rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
        net6V_transpose_mulVec (0, y)) 0 ≠ 0 := by
    rw [hjet0.2.2.2.2]; exact div_ne_zero hpsi3_num (mul_ne_zero (by norm_num) hh1)
  have hψ1_yyy_eq : iteratedDeriv 3 (fun y ↦
      tailReducedPsi 3 net6W2 g h b_w 3 net6V net6V (by decide) hg3 hh3 hdiff hbw_at hbw0
        hcond_f hh1_f rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
        net6V_transpose_mulVec (0, y)) 0 =
      iteratedDeriv 3 (fun y ↦
        tailReducedPsi 3 net6W2 g h b₀ 3 net6V net6V (by decide) hg3 hh3 hdiff hb₀_cd rfl
          hcond_f hh1_f rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
          net6V_transpose_mulVec (0, y)) 0 := by
    rw [hjet1.2.2.2.2, hjet0.2.2.2.2]
  have hψ1_yyy_ne := ne_of_eq_of_ne hψ1_yyy_eq hψ0_yyy_ne
  obtain ⟨δ₀, D₂₀, b₂₀_0, b₂₁_0, b₂₂_0, hδ₀, hD₂₀_form, _, hb₂₀_0_eq, _, _, hB_arms_0,
      hb_ne_0, hrate_0⟩ :=
    remark_L1971_pitchfork_extension net6W1 isFFCN_net6W2 hdiff hg3 hh3 hg0 hc0_eq
      hb₀_cd hcond_f hh1_f rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec
      net6V_ne_zero net6V_transpose_mulVec hjet0.2.1
      (by rw [hψ0_ylam]; exact hxlam) hψ0_yyy_ne (hs₀_W.mono fun _ h ↦ h.2)
  obtain ⟨hB₁₀, hB₂₀⟩ := hB_arms_0 (by
    rw [Set.inter_comm]
    exact (by rcases hD₂₀_form with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact .Ico hδ₀; exact .Ioc hδ₀] :
      IsBranchDomain D₂₀).inter_Ioo hδ₁)
  obtain ⟨δ₂, D₂₁, b₂₀_1, b₂₁_1, b₂₂_1, hδ₂, hD₂₁_form, hb₂₀_1_cd, hb₂₀_1_eq, hb₂₀_1_eqbr,
      hb₂₀_1_bif, hB_arms_1, hb_ne_1, hrate_1⟩ :=
    remark_L1971_pitchfork_extension net6W1 isFFCN_net6W2 hdiff hg3 hh3 hg0 hc1_eq
      hbw_at hcond_f hh1_f rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
      net6V_transpose_mulVec hjet1.2.1
      (by rw [hψ1_ylam]; exact mul_ne_zero three_ne_zero hxlam) hψ1_yyy_ne
      (hs₁_W.mono fun _ h ↦ h.2)
  obtain ⟨hB₁₁, hB₂₁⟩ := hB_arms_1 (by
    rw [Set.inter_comm]
    exact (by rcases hD₂₁_form with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact .Ico hδ₂; exact .Ioc hδ₂] :
      IsBranchDomain D₂₁).inter_Ioo hδ₁)
  have hb₂₀_1_bif' := hb₂₀_1_bif hc1_bif
  have hs₁_eq_b₂₀ : ∀ᶠ lam in 𝓝 (0 : ℝ), b₂₀_1 lam = ![s₁ lam, s₁ lam] := by
    have hIoo2 : Set.Ioo (-δ₂) δ₂ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ₂) hδ₂
    filter_upwards [hIoo2, hs₁_W] with lam hlam hW
    exact (hb₂₀_1_eq lam hlam).trans hW.1
  have htriv_phi : ∀ᶠ lam in 𝓝 (0 : ℝ), reducedTailPhi net6W2 g h b₀ (lam, 0) = 0 := by
    filter_upwards [hg0] with lam hgl
    simp [reducedTailPhi_apply, b₀, tailSystem_zero_right _ hdiff hgl]
  have hW₀_zero := eventually_tailComplementW_lam_zero_eq_zero 3 net6W2 g h b₀ 3 net6V net6V
    (by decide) hg3 hh3 hdiff hb₀_cd rfl hcond_f hh1_f rootMultiplicity_net6W2_three
    net6V_ne_zero net6V_mulVec net6V_ne_zero net6V_transpose_mulVec htriv_phi
  have hb₂₀_0_zero : ∀ᶠ lam in 𝓝 (0 : ℝ), b₂₀_0 lam = 0 := by
    have hIoo0 : Set.Ioo (-δ₀) δ₀ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ₀) hδ₀
    filter_upwards [hIoo0, hW₀_zero] with lam hlam hW
    exact (hb₂₀_0_eq lam hlam).trans hW
  have hs₂_ball := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hs₂_ev ((hs₂_cd.continuousAt).preimage_mem_nhds
      (by rw [hs₂0]; exact isOpen_univ.mem_nhds trivial)))
  obtain ⟨r₂, hr₂, hr₂_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hs₂_ev (Filter.inter_mem hs₁_eq_b₂₀ hb₂₀_0_zero))
  obtain ⟨U_s2, hUs2_o, h0Us2, hUs2_cd⟩ :=
    hs₂_cd.contDiffOn' (by norm_num : (1 : ℕ∞ω) ≤ 3) (by simp)
  obtain ⟨r_s2, hrs2, hrs2_ball⟩ := Metric.isOpen_iff.mp hUs2_o 0 h0Us2
  let δ := min (min δ₀ δ₂) (min δ₁ (min r₂ r_s2))
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₂) (lt_min hδ₁ (lt_min hr₂ hrs2))
  have hδ_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_δ₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_δ₁ : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_r₂ : δ ≤ r₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_rs2 : δ ≤ r_s2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub_δ₁ : Set.Ioo (-δ) δ ⊆ Set.Ioo (-δ₁) δ₁ := fun l hl ↦
    ⟨by linarith [hl.1, hδ_δ₁], by linarith [hl.2, hδ_δ₁]⟩
  have hsub_δ₂ : Set.Ioo (-δ) δ ⊆ Set.Ioo (-δ₂) δ₂ := fun l hl ↦
    ⟨by linarith [hl.1, hδ_δ₂], by linarith [hl.2, hδ_δ₂]⟩
  let κ₀ : ℝ := -iteratedDeriv 3 (fun y ↦ tailReducedPsi 3 net6W2 g h b₀ 3 net6V net6V (by decide)
      hg3 hh3 hdiff hb₀_cd rfl hcond_f hh1_f rootMultiplicity_net6W2_three net6V_ne_zero
      net6V_mulVec net6V_ne_zero net6V_transpose_mulVec (0, y)) 0 /
    (3 * deriv (fun lam ↦ deriv (fun y ↦ tailReducedPsi 3 net6W2 g h b₀ 3 net6V net6V (by decide)
      hg3 hh3 hdiff hb₀_cd rfl hcond_f hh1_f rootMultiplicity_net6W2_three net6V_ne_zero
      net6V_mulVec net6V_ne_zero net6V_transpose_mulVec (lam, y)) 0) 0)
  have hκ_eq :
      (-iteratedDeriv 3 (fun y ↦ tailReducedPsi 3 net6W2 g h b_w 3 net6V net6V (by decide) hg3 hh3
          hdiff hbw_at hbw0 hcond_f hh1_f rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec
          net6V_ne_zero net6V_transpose_mulVec (0, y)) 0 /
        (3 * deriv (fun lam ↦ deriv (fun y ↦ tailReducedPsi 3 net6W2 g h b_w 3 net6V net6V
          (by decide) hg3 hh3 hdiff hbw_at hbw0 hcond_f hh1_f rootMultiplicity_net6W2_three
          net6V_ne_zero net6V_mulVec net6V_ne_zero net6V_transpose_mulVec (lam, y)) 0) 0)) =
      (1 / 3 : ℝ) * κ₀ := by
    dsimp only [κ₀]; rw [hψ1_yyy_eq, hψ1_ylam, hψ0_ylam]; field_simp [hxlam]
  let D₂ : Set ℝ := if 0 < κ₀ then Set.Ico 0 δ else Set.Ioc (-δ) 0
  have hD₂_dom : IsBranchDomain D₂ := by
    dsimp only [D₂]; split_ifs <;> [exact .Ico hδ; exact .Ioc hδ]
  have hD₂_sub_Ioo : D₂ ⊆ Set.Ioo (-δ) δ := fun l hl ↦ by
    dsimp only [D₂] at hl; split_ifs at hl <;> exact ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hD₂_sub_D₂₀ : D₂ ⊆ D₂₀ := by
    rcases hD₂₀_form with ⟨hκ, rfl⟩ | ⟨hκ, rfl⟩
    · dsimp only [D₂]; split_ifs with h
      · exact Set.Ico_subset_Ico_right hδ_δ₀
      · exact absurd hκ h
    · dsimp only [D₂]; split_ifs with h
      · exact absurd h hκ.asymm
      · exact Set.Ioc_subset_Ioc_left (neg_le_neg hδ_δ₀)
  have hD₂_sub_D₂₁ : D₂ ⊆ D₂₁ := by
    rcases hD₂₀_form with ⟨hκ, _⟩ | ⟨hκ, _⟩ <;> rcases hD₂₁_form with ⟨hκ1, rfl⟩ | ⟨hκ1, rfl⟩
    · dsimp only [D₂]; split_ifs with h
      · exact Set.Ico_subset_Ico_right hδ_δ₂
      · exact absurd hκ h
    · exfalso; rw [hκ_eq] at hκ1; linarith
    · exfalso; rw [hκ_eq] at hκ1; linarith
    · dsimp only [D₂]; split_ifs with h
      · exact absurd h hκ.asymm
      · exact Set.Ioc_subset_Ioc_left (neg_le_neg hδ_δ₂)
  have hD₂_nhds₀ : 𝓝[D₂ \ {0}] (0 : ℝ) ≤ 𝓝[D₂₀ \ {0}] (0 : ℝ) :=
    nhdsWithin_mono 0 fun l ⟨hl, hn⟩ ↦ ⟨hD₂_sub_D₂₀ hl, hn⟩
  have hD₂_nhds₁ : 𝓝[D₂ \ {0}] (0 : ℝ) ≤ 𝓝[D₂₁ \ {0}] (0 : ℝ) :=
    nhdsWithin_mono 0 fun l ⟨hl, hn⟩ ↦ ⟨hD₂_sub_D₂₁ hl, hn⟩
  have hs₂_cd_Ioo : ContDiffOn ℝ 1 s₂ (Set.Ioo (-δ) δ) := by
    refine (by simpa using hUs2_cd : ContDiffOn ℝ 1 s₂ U_s2).mono fun l hl ↦ ?_
    exact hrs2_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hl.1, hδ_rs2], by linarith [hl.2, hδ_rs2]⟩)
  have hIoo_r₂ : ∀ lam ∈ Set.Ioo (-δ) δ, lam ∈ Metric.ball (0 : ℝ) r₂ := fun l hl ↦ by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hl.1, hδ_r₂], by linarith [hl.2, hδ_r₂]⟩
  have ht_s₂ : ∀ lam ∈ Set.Ioo (-δ) δ,
      tailSystem net6W2 g h (b_u lam, ![s₂ lam, s₂ lam], lam) = 0 := fun lam hlam ↦ by
    have hs := (hr₂_ball (hIoo_r₂ lam hlam)).1
    ext j; fin_cases j <;>
      simpa [tailSystem_apply, Fin.sum_univ_two, net6W2_apply, hdiff (s₂ lam) lam] using hs
  have ht_wu : ∀ lam ∈ Set.Ioo (-δ) δ,
      tailSystem net6W2 g h (b_u lam, ![b_w lam, b_u lam], lam) = 0 := fun lam hlam ↦ by
    have hb := hb_eq lam (hsub_δ₁ hlam)
    ext j; fin_cases j <;>
      · simp [tailSystem_apply, Fin.sum_univ_two, net6W2_apply, hdiff _ lam]; linarith [hb.1, hb.2]
  have ht_uw : ∀ lam ∈ Set.Ioo (-δ) δ,
      tailSystem net6W2 g h (b_u lam, ![b_u lam, b_w lam], lam) = 0 := fun lam hlam ↦ by
    have hb := hb_eq lam (hsub_δ₁ hlam)
    ext j; fin_cases j <;>
      · simp [tailSystem_apply, Fin.sum_univ_two, net6W2_apply, hdiff _ lam]; linarith [hb.1, hb.2]
  let B : Fin 11 → ℝ → Fin 5 → ℝ
    | 0 => fun lam ↦ joinVec 0 0 (b₂₁_0 lam)
    | 1 => fun lam ↦ joinVec 0 0 (b₂₂_0 lam)
    | 2 => fun lam ↦ joinVec ![b_u lam, b_u lam] (b_w lam) (b₂₁_1 lam)
    | 3 => fun lam ↦ joinVec ![b_u lam, b_u lam] (b_w lam) (b₂₂_1 lam)
    | 4 => fun lam ↦ joinVec ![b_u lam, b_u lam] (b_w lam) (b₂₀_1 lam)
    | 5 => fun lam ↦ joinVec ![b_w lam, b_u lam] (b_u lam) ![s₂ lam, s₂ lam]
    | 6 => fun lam ↦ joinVec ![b_w lam, b_u lam] (b_u lam) ![b_w lam, b_u lam]
    | 7 => fun lam ↦ joinVec ![b_w lam, b_u lam] (b_u lam) ![b_u lam, b_w lam]
    | 8 => fun lam ↦ joinVec ![b_u lam, b_w lam] (b_u lam) ![s₂ lam, s₂ lam]
    | 9 => fun lam ↦ joinVec ![b_u lam, b_w lam] (b_u lam) ![b_w lam, b_u lam]
    | 10 => fun lam ↦ joinVec ![b_u lam, b_w lam] (b_u lam) ![b_u lam, b_w lam]
  have hjoin_0 {c : Fin 2 → ℝ} {d : ℝ} {t : Fin 2 → ℝ} : joinVec c d t 0 = c 0 := by
    change joinVec c d t (Fin.castAdd 2 (Fin.castSucc (0 : Fin 2))) = c 0
    rw [joinVec_castAdd, Fin.snoc_castSucc]
  have hjoin_1 {c : Fin 2 → ℝ} {d : ℝ} {t : Fin 2 → ℝ} : joinVec c d t 1 = c 1 := by
    change joinVec c d t (Fin.castAdd 2 (Fin.castSucc (1 : Fin 2))) = c 1
    rw [joinVec_castAdd, Fin.snoc_castSucc]
  have hjoin_2 {c : Fin 2 → ℝ} {d : ℝ} {t : Fin 2 → ℝ} : joinVec c d t 2 = d := by
    change joinVec c d t (Fin.castAdd 2 (Fin.last 2)) = d
    rw [joinVec_castAdd, Fin.snoc_last]
  have hjoin_3 {c : Fin 2 → ℝ} {d : ℝ} {t : Fin 2 → ℝ} : joinVec c d t 3 = t 0 := by
    change joinVec c d t (Fin.natAdd 3 (0 : Fin 2)) = t 0
    rw [joinVec_natAdd]
  have hjoin_4 {c : Fin 2 → ℝ} {d : ℝ} {t : Fin 2 → ℝ} : joinVec c d t 4 = t 1 := by
    change joinVec c d t (Fin.natAdd 3 (1 : Fin 2)) = t 1
    rw [joinVec_natAdd]
  have hB0_eq : IsEquilibriumBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h) D₂
      (fun _ ↦ 0) := by
    refine ⟨hD₂_dom, rfl, continuousOn_const, fun lam hlam ↦ ?_⟩
    have hD₁ := hsub_δ₁ (hD₂_sub_Ioo hlam)
    have hc0_lam := hc0_eq.2.2.2 lam hD₁
    dsimp only [b₀] at hc0_lam
    have hres := (admissibleSystem_coalesce_eq_zero_iff_of_isFFCN net6W1 isFFCN_net6W2 g hdiff
      (0 : Fin 2 → ℝ) (0 : ℝ) (0 : Fin 2 → ℝ) lam).mpr
      ⟨hc0_lam, tailSystem_zero_right _ hdiff (hg0_on lam hD₁)⟩
    rwa [joinVec_zero] at hres
  have hB4_eq : IsEquilibriumBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h)
      (Set.Ioo (-δ) δ) (B 4) :=
    ⟨.Ioo hδ, hb₂₀_1_eqbr.2.1, hb₂₀_1_eqbr.2.2.1.mono fun l hl ↦ ⟨hsub_δ₁ hl, hsub_δ₂ hl⟩,
      fun l hl ↦ hb₂₀_1_eqbr.2.2.2 l ⟨hsub_δ₁ hl, hsub_δ₂ hl⟩⟩
  have hB5_eq : IsEquilibriumBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h)
      (Set.Ioo (-δ) δ) (B 5) :=
    isEquilibriumBranch_joinVec isFFCN_net6W2 hdiff hc2_eq hsub_δ₁ (.Ioo hδ)
      (by ext j; fin_cases j <;> simp [hs₂0])
      (continuousOn_pi.mpr fun j ↦ by fin_cases j <;> exact hs₂_cd_Ioo.continuousOn) ht_s₂
  have hB6_eq : IsEquilibriumBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h)
      (Set.Ioo (-δ) δ) (B 6) :=
    isEquilibriumBranch_joinVec isFFCN_net6W2 hdiff hc2_eq hsub_δ₁ (.Ioo hδ)
      (by ext j; fin_cases j <;> simp [hbw0, hbu0])
      (continuousOn_pi.mpr fun j ↦ by
        fin_cases j <;> [exact (hbw_cd.mono hsub_δ₁).continuousOn;
          exact (hbu_cd.mono hsub_δ₁).continuousOn]) ht_wu
  have hB7_eq : IsEquilibriumBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h)
      (Set.Ioo (-δ) δ) (B 7) :=
    isEquilibriumBranch_joinVec isFFCN_net6W2 hdiff hc2_eq hsub_δ₁ (.Ioo hδ)
      (by ext j; fin_cases j <;> simp [hbw0, hbu0])
      (continuousOn_pi.mpr fun j ↦ by
        fin_cases j <;> [exact (hbu_cd.mono hsub_δ₁).continuousOn;
          exact (hbw_cd.mono hsub_δ₁).continuousOn]) ht_uw
  have hB8_eq : IsEquilibriumBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h)
      (Set.Ioo (-δ) δ) (B 8) :=
    isEquilibriumBranch_joinVec isFFCN_net6W2 hdiff hc3_eq hsub_δ₁ (.Ioo hδ)
      (by ext j; fin_cases j <;> simp [hs₂0])
      (continuousOn_pi.mpr fun j ↦ by fin_cases j <;> exact hs₂_cd_Ioo.continuousOn) ht_s₂
  have hB9_eq : IsEquilibriumBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h)
      (Set.Ioo (-δ) δ) (B 9) :=
    isEquilibriumBranch_joinVec isFFCN_net6W2 hdiff hc3_eq hsub_δ₁ (.Ioo hδ)
      (by ext j; fin_cases j <;> simp [hbw0, hbu0])
      (continuousOn_pi.mpr fun j ↦ by
        fin_cases j <;> [exact (hbw_cd.mono hsub_δ₁).continuousOn;
          exact (hbu_cd.mono hsub_δ₁).continuousOn]) ht_wu
  have hB10_eq : IsEquilibriumBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h)
      (Set.Ioo (-δ) δ) (B 10) :=
    isEquilibriumBranch_joinVec isFFCN_net6W2 hdiff hc3_eq hsub_δ₁ (.Ioo hδ)
      (by ext j; fin_cases j <;> simp [hbw0, hbu0])
      (continuousOn_pi.mpr fun j ↦ by
        fin_cases j <;> [exact (hbu_cd.mono hsub_δ₁).continuousOn;
          exact (hbw_cd.mono hsub_δ₁).continuousOn]) ht_uw
  have hB_nz_Ioo : ∀ k : Fin 11, 4 ≤ (k : ℕ) → ∀ lam ∈ Set.Ioo (-δ) δ, lam ≠ 0 → B k lam ≠ 0 := by
    intro k hk lam hlam hne h0
    obtain ⟨hbu, hbw, _⟩ := hb_pt_ne lam (hsub_δ₁ hlam) hne
    rcases fin11_ge4_cases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [B] at h0
    · exact hbu (by simpa [hjoin_0] using congrFun h0 0)
    · exact hbw (by simpa [hjoin_0] using congrFun h0 0)
    · exact hbw (by simpa [hjoin_0] using congrFun h0 0)
    · exact hbw (by simpa [hjoin_0] using congrFun h0 0)
    · exact hbu (by simpa [hjoin_0] using congrFun h0 0)
    · exact hbu (by simpa [hjoin_0] using congrFun h0 0)
    · exact hbu (by simpa [hjoin_0] using congrFun h0 0)
  have hD₂_sub_inter0 : D₂ ⊆ Set.Ioo (-δ₁) δ₁ ∩ D₂₀ := fun l hl ↦
    ⟨hsub_δ₁ (hD₂_sub_Ioo hl), hD₂_sub_D₂₀ hl⟩
  have hD₂_sub_inter1 : D₂ ⊆ Set.Ioo (-δ₁) δ₁ ∩ D₂₁ := fun l hl ↦
    ⟨hsub_δ₁ (hD₂_sub_Ioo hl), hD₂_sub_D₂₁ hl⟩
  have hB_D2 : ∀ k : Fin 11,
      IsBifurcationBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h) D₂ (B k) := by
    intro k
    rcases fin11_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isBifurcationBranch_mono_of_ne_zero (by dsimp only [B, b₀]; exact hB₁₀.1) hD₂_dom
        hD₂_sub_inter0 fun lam hlam hne h0 ↦ by
          have hb0 := (hb_ne_0 lam ⟨hD₂_sub_D₂₀ hlam, hne⟩).2.1
          have hb0_z := (hr₂_ball (hIoo_r₂ lam (hD₂_sub_Ioo hlam))).2.2
          apply hb0; rw [hb0_z]
          ext j; exact by simpa [B, joinVec_natAdd] using congrFun h0 (Fin.natAdd 3 j)
    · exact isBifurcationBranch_mono_of_ne_zero (by dsimp only [B, b₀]; exact hB₂₀.1) hD₂_dom
        hD₂_sub_inter0 fun lam hlam hne h0 ↦ by
          have hb0 := (hb_ne_0 lam ⟨hD₂_sub_D₂₀ hlam, hne⟩).2.2
          have hb0_z := (hr₂_ball (hIoo_r₂ lam (hD₂_sub_Ioo hlam))).2.2
          apply hb0; rw [hb0_z]
          ext j; exact by simpa [B, joinVec_natAdd] using congrFun h0 (Fin.natAdd 3 j)
    · exact isBifurcationBranch_mono_of_ne_zero (by dsimp only [B]; exact hB₁₁.1) hD₂_dom
        hD₂_sub_inter1 fun lam hlam hne h0 ↦
          (hb_pt_ne lam (hsub_δ₁ (hD₂_sub_Ioo hlam)) hne).1
            (by have hc := congrFun h0 0; dsimp only [B] at hc; rwa [hjoin_0] at hc)
    · exact isBifurcationBranch_mono_of_ne_zero (by dsimp only [B]; exact hB₂₁.1) hD₂_dom
        hD₂_sub_inter1 fun lam hlam hne h0 ↦
          (hb_pt_ne lam (hsub_δ₁ (hD₂_sub_Ioo hlam)) hne).1
            (by have hc := congrFun h0 0; dsimp only [B] at hc; rwa [hjoin_0] at hc)
    · exact isBifurcationBranch_mono_of_ne_zero hB4_eq hD₂_dom hD₂_sub_Ioo
        fun lam hlam ↦ hB_nz_Ioo 4 (by norm_num) lam (hD₂_sub_Ioo hlam)
    · exact isBifurcationBranch_mono_of_ne_zero hB5_eq hD₂_dom hD₂_sub_Ioo
        fun lam hlam ↦ hB_nz_Ioo 5 (by norm_num) lam (hD₂_sub_Ioo hlam)
    · exact isBifurcationBranch_mono_of_ne_zero hB6_eq hD₂_dom hD₂_sub_Ioo
        fun lam hlam ↦ hB_nz_Ioo 6 (by norm_num) lam (hD₂_sub_Ioo hlam)
    · exact isBifurcationBranch_mono_of_ne_zero hB7_eq hD₂_dom hD₂_sub_Ioo
        fun lam hlam ↦ hB_nz_Ioo 7 (by norm_num) lam (hD₂_sub_Ioo hlam)
    · exact isBifurcationBranch_mono_of_ne_zero hB8_eq hD₂_dom hD₂_sub_Ioo
        fun lam hlam ↦ hB_nz_Ioo 8 (by norm_num) lam (hD₂_sub_Ioo hlam)
    · exact isBifurcationBranch_mono_of_ne_zero hB9_eq hD₂_dom hD₂_sub_Ioo
        fun lam hlam ↦ hB_nz_Ioo 9 (by norm_num) lam (hD₂_sub_Ioo hlam)
    · exact isBifurcationBranch_mono_of_ne_zero hB10_eq hD₂_dom hD₂_sub_Ioo
        fun lam hlam ↦ hB_nz_Ioo 10 (by norm_num) lam (hD₂_sub_Ioo hlam)
  have hB_Ioo : ∀ k : Fin 11, 4 ≤ (k : ℕ) →
      IsBifurcationBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h)
        (Set.Ioo (-δ) δ) (B k) := by
    intro k hk
    rcases fin11_ge4_cases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isBifurcationBranch_mono_of_ne_zero hB4_eq (.Ioo hδ) Subset.rfl
        (hB_nz_Ioo 4 (by norm_num))
    · exact isBifurcationBranch_mono_of_ne_zero hB5_eq (.Ioo hδ) Subset.rfl
        (hB_nz_Ioo 5 (by norm_num))
    · exact isBifurcationBranch_mono_of_ne_zero hB6_eq (.Ioo hδ) Subset.rfl
        (hB_nz_Ioo 6 (by norm_num))
    · exact isBifurcationBranch_mono_of_ne_zero hB7_eq (.Ioo hδ) Subset.rfl
        (hB_nz_Ioo 7 (by norm_num))
    · exact isBifurcationBranch_mono_of_ne_zero hB8_eq (.Ioo hδ) Subset.rfl
        (hB_nz_Ioo 8 (by norm_num))
    · exact isBifurcationBranch_mono_of_ne_zero hB9_eq (.Ioo hδ) Subset.rfl
        (hB_nz_Ioo 9 (by norm_num))
    · exact isBifurcationBranch_mono_of_ne_zero hB10_eq (.Ioo hδ) Subset.rfl
        (hB_nz_Ioo 10 (by norm_num))
  have hB_dist : ∀ i j : Fin 11, i ≠ j → ∀ lam ∈ D₂ \ {0}, B i lam ≠ B j lam := by
    intro i j hij lam ⟨hlam, hne⟩
    have hIoo := hD₂_sub_Ioo hlam
    obtain ⟨hbu, hbw, hbuw⟩ := hb_pt_ne lam (hsub_δ₁ hIoo) hne
    have hne0 := hb_ne_0 lam ⟨hD₂_sub_D₂₀ hlam, hne⟩
    have hne1 := hb_ne_1 lam ⟨hD₂_sub_D₂₁ hlam, hne⟩
    have hsync_wu (s' : ℝ) : (![s', s'] : Fin 2 → ℝ) ≠ ![b_w lam, b_u lam] := fun heq ↦
      hbuw ((congrFun heq 0).symm.trans (congrFun heq 1)).symm
    have hsync_uw (s' : ℝ) : (![s', s'] : Fin 2 → ℝ) ≠ ![b_u lam, b_w lam] := fun heq ↦
      hbuw ((congrFun heq 0).symm.trans (congrFun heq 1))
    have hwu_uw : (![b_w lam, b_u lam] : Fin 2 → ℝ) ≠ ![b_u lam, b_w lam] := fun heq ↦
      hbuw (congrFun heq 0).symm
    let grp : Fin 11 → Fin 4
      | 0 | 1 => 0
      | 2 | 3 | 4 => 1
      | 5 | 6 | 7 => 2
      | 8 | 9 | 10 => 3
    have hpair (k : Fin 11) :
        (grp k = 0 ∧ B k lam 0 = 0 ∧ B k lam 1 = 0) ∨
        (grp k = 1 ∧ B k lam 0 = b_u lam ∧ B k lam 1 = b_u lam) ∨
        (grp k = 2 ∧ B k lam 0 = b_w lam ∧ B k lam 1 = b_u lam) ∨
        (grp k = 3 ∧ B k lam 0 = b_u lam ∧ B k lam 1 = b_w lam) := by
      rcases fin11_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [grp, B, hjoin_0, hjoin_1]
    intro heq
    have h0eq : B i lam 0 = B j lam 0 := congrFun heq 0
    have h1eq : B i lam 1 = B j lam 1 := congrFun heq 1
    have hgrp : grp i = grp j := by
      rcases hpair i with ⟨hi, hi0, hi1⟩ | ⟨hi, hi0, hi1⟩ | ⟨hi, hi0, hi1⟩ |
          ⟨hi, hi0, hi1⟩ <;>
        rcases hpair j with ⟨hj, hj0, hj1⟩ | ⟨hj, hj0, hj1⟩ | ⟨hj, hj0, hj1⟩ |
          ⟨hj, hj0, hj1⟩
      · exact hi.trans hj.symm
      · exact (hbu (hj0.symm.trans (h0eq.symm.trans hi0))).elim
      · exact (hbw (hj0.symm.trans (h0eq.symm.trans hi0))).elim
      · exact (hbu (hj0.symm.trans (h0eq.symm.trans hi0))).elim
      · exact (hbu (hi0.symm.trans (h0eq.trans hj0))).elim
      · exact hi.trans hj.symm
      · exact (hbuw (hi0.symm.trans (h0eq.trans hj0))).elim
      · exact (hbuw (hi1.symm.trans (h1eq.trans hj1))).elim
      · exact (hbw (hi0.symm.trans (h0eq.trans hj0))).elim
      · exact (hbuw (hj0.symm.trans (h0eq.symm.trans hi0))).elim
      · exact hi.trans hj.symm
      · exact (hbuw (hj0.symm.trans (h0eq.symm.trans hi0))).elim
      · exact (hbu (hi0.symm.trans (h0eq.trans hj0))).elim
      · exact (hbuw (hj1.symm.trans (h1eq.symm.trans hi1))).elim
      · exact (hbuw (hi0.symm.trans (h0eq.trans hj0))).elim
      · exact hi.trans hj.symm
    rcases fin11_same_grp_cases rfl hij hgrp with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      dsimp only [B] at heq
    · exact hne0.1 (joinVec_inj heq).2.2
    · exact hne0.1.symm (joinVec_inj heq).2.2
    · exact hne1.1 (joinVec_inj heq).2.2
    · exact hne1.2.1 (joinVec_inj heq).2.2
    · exact hne1.1.symm (joinVec_inj heq).2.2
    · exact hne1.2.2 (joinVec_inj heq).2.2
    · exact hne1.2.1.symm (joinVec_inj heq).2.2
    · exact hne1.2.2.symm (joinVec_inj heq).2.2
    · exact hsync_wu _ (joinVec_inj heq).2.2
    · exact hsync_uw _ (joinVec_inj heq).2.2
    · exact (hsync_wu _).symm (joinVec_inj heq).2.2
    · exact hwu_uw (joinVec_inj heq).2.2
    · exact (hsync_uw _).symm (joinVec_inj heq).2.2
    · exact hwu_uw.symm (joinVec_inj heq).2.2
    · exact hsync_wu _ (joinVec_inj heq).2.2
    · exact hsync_uw _ (joinVec_inj heq).2.2
    · exact (hsync_wu _).symm (joinVec_inj heq).2.2
    · exact hwu_uw (joinVec_inj heq).2.2
    · exact (hsync_uw _).symm (joinVec_inj heq).2.2
    · exact hwu_uw.symm (joinVec_inj heq).2.2
  have hB_nz_D2 : ∀ k : Fin 11, ∀ lam ∈ D₂ \ {0}, B k lam ≠ 0 := by
    intro k lam ⟨hlam, hne⟩
    have hIoo := hD₂_sub_Ioo hlam
    have hne0 := hb_ne_0 lam ⟨hD₂_sub_D₂₀ hlam, hne⟩
    have hb0z := (hr₂_ball (hIoo_r₂ lam hIoo)).2.2
    rcases fin11_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun h0 ↦ hne0.2.1 (by
        dsimp only [B] at h0; rw [← joinVec_zero (m₁ := 2) (m₂ := 2)] at h0
        exact (joinVec_inj h0).2.2.trans hb0z.symm)
    · exact fun h0 ↦ hne0.2.2 (by
        dsimp only [B] at h0; rw [← joinVec_zero (m₁ := 2) (m₂ := 2)] at h0
        exact (joinVec_inj h0).2.2.trans hb0z.symm)
    · exact fun h0 ↦ (hb_pt_ne lam (hsub_δ₁ hIoo) hne).1
        (by have hc := congrFun h0 0; dsimp only [B] at hc; rwa [hjoin_0] at hc)
    · exact fun h0 ↦ (hb_pt_ne lam (hsub_δ₁ hIoo) hne).1
        (by have hc := congrFun h0 0; dsimp only [B] at hc; rwa [hjoin_0] at hc)
    · exact hB_nz_Ioo 4 (by norm_num) lam hIoo hne
    · exact hB_nz_Ioo 5 (by norm_num) lam hIoo hne
    · exact hB_nz_Ioo 6 (by norm_num) lam hIoo hne
    · exact hB_nz_Ioo 7 (by norm_num) lam hIoo hne
    · exact hB_nz_Ioo 8 (by norm_num) lam hIoo hne
    · exact hB_nz_Ioo 9 (by norm_num) lam hIoo hne
    · exact hB_nz_Ioo 10 (by norm_num) lam hIoo hne
  have hB_sqrt : ∀ k : Fin 11, (k : ℕ) < 4 → ∀ d : Fin 2, ∃ c > (0 : ℝ),
      Tendsto (fun lam ↦ |B k lam (Fin.natAdd 3 d)| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c) := by
    intro k hk d
    have hvd : net6V d ≠ 0 := by
      have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      fin_cases d <;> simp [net6V_def, hsq]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by revert k hk; decide) with
      rfl | rfl | rfl | rfl
    · obtain ⟨c, hc, hl, _⟩ := hrate_0 d hvd
      exact ⟨c, hc, by simpa [B, joinVec_natAdd] using hl.mono_left hD₂_nhds₀⟩
    · obtain ⟨c, hc, _, hl⟩ := hrate_0 d hvd
      exact ⟨c, hc, by simpa [B, joinVec_natAdd] using hl.mono_left hD₂_nhds₀⟩
    · obtain ⟨c, hc, hl, _⟩ := hrate_1 d hvd
      exact ⟨c, hc, by simpa [B, joinVec_natAdd] using hl.mono_left hD₂_nhds₁⟩
    · obtain ⟨c, hc, _, hl⟩ := hrate_1 d hvd
      exact ⟨c, hc, by simpa [B, joinVec_natAdd] using hl.mono_left hD₂_nhds₁⟩
  have hB_lin : ∀ k : Fin 11, 4 ≤ (k : ℕ) → ∀ cell : Fin 5, ∃ c > (0 : ℝ),
      Tendsto (fun lam ↦ |B k lam cell| / |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c) := by
    have hbu_diff := hbu_at.differentiableAt (by norm_num)
    have hbw_diff := hbw_at.differentiableAt (by norm_num)
    have hs₁_diff := hs₁_cd.differentiableAt (by norm_num)
    have hs₂_diff := hs₂_cd.differentiableAt (by norm_num)
    have hs₁_der_ne : deriv s₁ 0 ≠ 0 := by rw [hs₁_der]; exact mul_ne_zero (by norm_num) hbw_ne
    have hs₂_der_ne : deriv s₂ 0 ≠ 0 := by rw [hs₂_der]; exact mul_ne_zero (by norm_num) hbu_ne
    have hl_u := linear_rate_of_deriv_ne_zero (D := D₂) hbu_diff hbu0 hbu_ne
    have hl_w := linear_rate_of_deriv_ne_zero (D := D₂) hbw_diff hbw0 hbw_ne
    have hl_s1 : 0 < |deriv s₁ 0| ∧
        Tendsto (fun lam ↦ |b₂₀_1 lam 0| / |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 |deriv s₁ 0|) := by
      refine ⟨abs_pos.mpr hs₁_der_ne, ?_⟩
      have hev : (fun lam ↦ |b₂₀_1 lam 0| / |lam|) =ᶠ[𝓝[D₂ \ {0}] 0]
          fun lam ↦ |s₁ lam| / |lam| :=
        ((hs₁_eq_b₂₀.mono fun lam h ↦ by simp [h]).filter_mono nhdsWithin_le_nhds)
      exact (linear_rate_of_deriv_ne_zero (D := D₂) hs₁_diff hs₁0 hs₁_der_ne).2.congr' hev.symm
    have hl_s1' : 0 < |deriv s₁ 0| ∧
        Tendsto (fun lam ↦ |b₂₀_1 lam 1| / |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 |deriv s₁ 0|) := by
      refine ⟨abs_pos.mpr hs₁_der_ne, ?_⟩
      have hev : (fun lam ↦ |b₂₀_1 lam 1| / |lam|) =ᶠ[𝓝[D₂ \ {0}] 0]
          fun lam ↦ |s₁ lam| / |lam| :=
        ((hs₁_eq_b₂₀.mono fun lam h ↦ by simp [h]).filter_mono nhdsWithin_le_nhds)
      exact (linear_rate_of_deriv_ne_zero (D := D₂) hs₁_diff hs₁0 hs₁_der_ne).2.congr' hev.symm
    have hl_s2 := linear_rate_of_deriv_ne_zero (D := D₂) hs₂_diff hs₂0 hs₂_der_ne
    intro k hk cell
    rcases fin11_ge4_cases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases cell with rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [B] <;>
      simp only [hjoin_0, hjoin_1, hjoin_2, hjoin_3, hjoin_4,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    all_goals first | exact ⟨_, hl_u⟩ | exact ⟨_, hl_w⟩ | exact ⟨_, hl_s1⟩ |
      exact ⟨_, hl_s1'⟩ | exact ⟨_, hl_s2⟩
  refine ⟨δ, D₂, B, hδ, ?_, hB0_eq, hB_D2, hB_Ioo, hB_dist, hB_nz_D2, hB_sqrt, hB_lin⟩
  dsimp only [D₂]; split_ifs <;> [exact .inl rfl; exact .inr rfl]

/-- **Erratum 1 (`main.tex:1991–1993`)**: along both `N₁` branches `c₂ = (b_w, b_u, b_u)` and
`c₃ = (b_u, b_w, b_u)` (`b_c = b_u`), the mixed second derivative `ψ_{yλ}(0, 0)` vanishes
identically for **every** admissible `(g, h)` satisfying the generic Network 6 hypotheses. -/
theorem net6_psi_ylam_zero_for_bu {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 4 g (0, 0)) (hh : ContDiffAt ℝ 4 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + 3 * deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hh1 : deriv (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
      3 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0) :
    ∃ (δ : ℝ) (b_u b_w : ℝ → ℝ) (hbu_cd : ContDiffAt ℝ 3 b_u 0) (hbu0 : b_u 0 = 0),
      0 < δ ∧
      IsBifurcationBranch (admissibleSystem net6W1 g h) (Set.Ioo (-δ) δ)
        (fun lam ↦ ![b_w lam, b_u lam, b_u lam]) ∧
      IsBifurcationBranch (admissibleSystem net6W1 g h) (Set.Ioo (-δ) δ)
        (fun lam ↦ ![b_u lam, b_w lam, b_u lam]) ∧
      ∀ (hg3 : ContDiffAt ℝ 3 g (0, 0)) (hh3 : ContDiffAt ℝ 3 h (0, 0, 0))
        (hcond_f : fderiv ℝ g (0, 0) (1, 0) + 3 * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
        (hh1_f : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0),
        deriv (fun lam ↦ deriv (fun y ↦
          tailReducedPsi 3 net6W2 g h b_u 3 net6V net6V (by decide) hg3 hh3 hdiff hbu_cd hbu0
            hcond_f hh1_f rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec
            net6V_ne_zero net6V_transpose_mulVec (lam, y)) 0) 0 = 0 := by
  obtain ⟨δ, b_u, b_w, hδ, hbu_cd, hbw_cd, hbu0, hbw0, hbu_der, _, _, _, hb_pt_ne, _, hb_eq⟩ :=
    exists_twoCell_core_branches (k := 3) (by decide) hdiff hg hh hg0 hcond hh1 hxx hxlam
  have hIoo : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hbu_at := hbu_cd.contDiffAt hIoo
  refine ⟨δ, b_u, b_w, hbu_at, hbu0, hδ, ?_, ?_, fun hg3 hh3 hcond_f hh1_f ↦ ?_⟩
  · refine ⟨⟨.Ioo hδ, ?_, continuousOn_pi.mpr fun i ↦ ?_, fun l hl ↦ ?_⟩,
      frequently_ne_zero_nhdsWithin_of_isBranchDomain (.Ioo hδ) fun l hl hne h0 ↦
        (hb_pt_ne l hl hne).1 (by simpa using congrFun h0 1)⟩
    · ext i; fin_cases i <;> simp [hbw0, hbu0]
    · fin_cases i <;> [exact hbw_cd.continuousOn; exact hbu_cd.continuousOn;
        exact hbu_cd.continuousOn]
    · ext i; fin_cases i <;>
        [(simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ l]; linarith [(hb_eq l hl).2]);
         simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ l, (hb_eq l hl).1];
         simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ l, (hb_eq l hl).1]]
  · refine ⟨⟨.Ioo hδ, ?_, continuousOn_pi.mpr fun i ↦ ?_, fun l hl ↦ ?_⟩,
      frequently_ne_zero_nhdsWithin_of_isBranchDomain (.Ioo hδ) fun l hl hne h0 ↦
        (hb_pt_ne l hl hne).1 (by simpa using congrFun h0 0)⟩
    · ext i; fin_cases i <;> simp [hbw0, hbu0]
    · fin_cases i <;> [exact hbu_cd.continuousOn; exact hbw_cd.continuousOn;
        exact hbu_cd.continuousOn]
    · ext i; fin_cases i <;>
        [simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ l, (hb_eq l hl).1];
         (simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ l]; linarith [(hb_eq l hl).2]);
         simp [admissibleSystem_apply, Fin.sum_univ_three, hdiff _ l, (hb_eq l hl).1]]
  · have hj := (net6_psi_jets_and_triv hdiff hg3 hh3 hg0 hbu_at hbu0 hcond_f hh1_f).2.2.2.1
    rw [hj, hbu_der]
    field_simp [hxx]; ring

/-- **Errata 2 & 3 (`main.tex:1999, 2022`)**: on `g(x, λ) = (-3 + λ) x + x² / 2` and
`h(u, v, λ) = u - v`, `h₁ = 1`, `g_{xx} + 3 h_{11} = 1 ≠ 0`, `g_{xλ} + 3 h_{1λ} = 1 ≠ 0`, and all
higher derivatives of `h` and third derivative of `g` vanish:
1. `main.tex:1999` predicts `ψ_{yyy}(0, 0) = -3 / 4 < 0` and pitchfork branches on `λ ≥ 0`,
   whereas the true value is `ψ_{yyy}(0, 0) = +3 / 4 > 0`, and
   `tailSystem net6W2 g h (0, ![x₄, x₅], λ) = 0`
   with `x₄ ≠ x₅` has no solutions on `0 < λ < 4` (and pitchfork solutions on `-1 < λ ≤ 0`);
2. `main.tex:2022` claims all `11` bifurcation branches have square-root growth rate, whereas `7`
   of the `11` bifurcation branches (`B 4, …, B 10` extending `c₁, c₂, c₃`) exist on a two-sided
   interval `(-δ, δ)` and have strictly linear growth rate `|B k lam cell| / |lam| → c > 0` in
   every cell. -/
theorem net6_pitchfork_counterexample :
    let g : ℝ × ℝ → ℝ := fun q ↦ (-3 + q.2) * q.1 + q.1 ^ 2 / 2
    let h : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 - q.2.1
    IsDiffusive h ∧
      (deriv (fun x ↦ g (x, 0)) 0 + 3 * deriv (fun u ↦ h (u, 0, 0)) 0 = 0) ∧
      deriv (fun u ↦ h (u, 0, 0)) 0 = 1 ∧
      (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 3 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 = 1) ∧
      (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 = 1) ∧
      (∃ (hg3 : ContDiffAt ℝ 3 g (0, 0)) (hh3 : ContDiffAt ℝ 3 h (0, 0, 0))
        (hcond_f : fderiv ℝ g (0, 0) (1, 0) + 3 * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
        (hh1_f : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0),
        iteratedDeriv 3 (fun y ↦
          tailReducedPsi 3 net6W2 g h 0 3 net6V net6V (by decide) hg3 hh3
            (fun _ _ ↦ sub_self _) contDiffAt_const rfl hcond_f hh1_f
            rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
            net6V_transpose_mulVec (0, y)) 0 = 3 / 4) ∧
      (∀ lam ∈ Set.Ioo (0 : ℝ) 4, ∀ x₄ x₅ : ℝ, x₄ ≠ x₅ →
        tailSystem net6W2 g h (0, ![x₄, x₅], lam) ≠ 0) ∧
      (∀ lam ∈ Set.Ioc (-1 : ℝ) 0,
        let d := Real.sqrt (4 * lam * (lam - 4))
        tailSystem net6W2 g h (0, ![-lam + d / 2, -lam - d / 2], lam) = 0 ∧
        tailSystem net6W2 g h (0, ![-lam - d / 2, -lam + d / 2], lam) = 0) ∧
      (∃ (δ : ℝ) (D₂ : Set ℝ) (B : Fin 11 → ℝ → Fin 5 → ℝ),
        0 < δ ∧ (D₂ = Set.Ico 0 δ ∨ D₂ = Set.Ioc (-δ) 0) ∧
        (∀ k : Fin 11, 4 ≤ (k : ℕ) →
          IsBifurcationBranch (admissibleSystem (coalesceMatrix net6W1 net6W2) g h)
            (Set.Ioo (-δ) δ) (B k)) ∧
        (∀ i j : Fin 11, i ≠ j → ∀ lam ∈ D₂ \ {0}, B i lam ≠ B j lam) ∧
        (∀ k : Fin 11, 4 ≤ (k : ℕ) → ∀ cell : Fin 5, ∃ c > (0 : ℝ),
          Tendsto (fun lam ↦ |B k lam cell| / |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c))) := by
  intro g h
  obtain ⟨hdiff, hh1, hxlam, hxx⟩ := quad_counterexample_derivs (-3) 3
  have hg_cd : ContDiff ℝ ⊤ g := by dsimp [g]; fun_prop
  have hh_cd : ContDiff ℝ ⊤ h := by dsimp [h]; fun_prop
  have hg4 : ContDiffAt ℝ 4 g (0, 0) := hg_cd.contDiffAt.of_le (by simp)
  have hh4 : ContDiffAt ℝ 4 h (0, 0, 0) := hh_cd.contDiffAt.of_le (by simp)
  have hg3 : ContDiffAt ℝ 3 g (0, 0) := hg4.of_le (by norm_num)
  have hh3 : ContDiffAt ℝ 3 h (0, 0, 0) := hh4.of_le (by norm_num)
  have hg_d := hg3.differentiableAt (by norm_num)
  have hh_d := hh3.differentiableAt (by norm_num)
  have hcond : deriv (fun x ↦ g (x, 0)) 0 + 3 * deriv (fun u ↦ h (u, 0, 0)) 0 = 0 := by
    have hgx : deriv (fun x ↦ g (x, 0)) 0 = -3 := by
      have hfn : (fun x ↦ g (x, 0)) = fun x ↦ -3 * x + x ^ 2 / 2 := funext fun x ↦ by
        simp [g]
      rw [hfn]
      have hd := ((hasDerivAt_id (0 : ℝ)).const_mul (-3 : ℝ)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2)
      exact hd.deriv.trans (by norm_num)
    rw [hgx, hh1]; norm_num
  have hxlam3 : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 = 1 := by
    simpa [g, h] using hxlam
  have hxx3 : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
      3 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 = 1 := by
    simpa [g, h] using hxx
  have hcond_f : fderiv ℝ g (0, 0) (1, 0) + 3 * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0 := by
    rw [← deriv_g_eq_fderiv hg_d, ← deriv_h_eq_fderiv hh_d]; exact hcond
  have hh1_f : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0 := by
    rw [← deriv_h_eq_fderiv hh_d, hh1]; exact one_ne_zero
  have hL : fderiv ℝ h = fun _ ↦ ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := by
    let L : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    exact funext fun p ↦ (L.hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [L, h])).fderiv
  have hh2_0 : fderiv ℝ (fderiv ℝ h) (0, 0, 0) = 0 := by rw [hL, fderiv_const_apply]
  have hh3_0 : fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0) = 0 := by
    have hh2' : fderiv ℝ (fderiv ℝ h) = fun _ ↦ 0 := funext fun _ ↦ by rw [hL, fderiv_const_apply]
    rw [hh2', fderiv_const_apply]
  have hh11_0 : iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 = 0 := by
    rw [iteratedDeriv_two_h_eq_fderiv (hh3.of_le (by norm_num)), hh2_0]; simp
  have hg3_0 : fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (0, 0) (1, 0) (1, 0) (1, 0) = 0 := by
    have hg3_eq : iteratedDeriv 3 (fun x : ℝ ↦ g (x, 0)) 0 = 0 := by
      have hfn : (fun x : ℝ ↦ g (x, 0)) = fun x ↦ -3 * x + x ^ 2 / 2 := funext fun x ↦ by
        simp [g]
      rw [hfn, show (3 : ℕ) = 1 + 2 from rfl, iteratedDeriv_succ', iteratedDeriv_succ',
        iteratedDeriv_one]
      have hd1 : deriv (fun x : ℝ ↦ -3 * x + x ^ 2 / 2) = fun x ↦ -3 + x := funext fun x ↦ by
        have hd := ((hasDerivAt_id x).const_mul (-3 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)
        exact hd.deriv.trans (by ring)
      rw [hd1, show deriv (fun x : ℝ ↦ -3 + x) = fun _ ↦ (1 : ℝ) from
        funext fun x ↦ ((hasDerivAt_const x (-3 : ℝ)).add (hasDerivAt_id x)).deriv.trans
          (by ring), deriv_const]
    have hι : iteratedDeriv 3 (fun x : ℝ ↦ g (x, 0)) 0 =
        fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (0, 0) (1, 0) (1, 0) (1, 0) := by
      let γ : ℝ → ℝ × ℝ := fun x ↦ (x, 0)
      let f₁ : ℝ → ℝ := fun x ↦ fderiv ℝ g (γ x) (1, 0)
      let f₂ : ℝ → ℝ := fun x ↦ fderiv ℝ (fderiv ℝ g) (γ x) (1, 0) (1, 0)
      have hd1 : deriv (fun x ↦ g (x, 0)) = f₁ := funext fun x ↦
        ((hg_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ)))).deriv
      have hd2 : deriv f₁ = f₂ := funext fun x ↦ by
        have hd := (((hg_cd.contDiffAt.fderiv_right (m := 2) (by norm_num)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ)))).clm_apply
              (hasDerivAt_const x ((1 : ℝ), (0 : ℝ)))
        simpa [f₁, f₂, γ] using hd.deriv
      have hd3 : HasDerivAt f₂
          (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (0, 0) (1, 0) (1, 0) (1, 0)) 0 := by
        have hd := (((hg3.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv
          (by norm_num)).comp 0 (f := γ) ((hasDerivAt_id (0 : ℝ)).prodMk
            (hasDerivAt_const (0 : ℝ) (0 : ℝ))).hasFDerivAt |>.clm_apply
              (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (0 : ℝ))).clm_apply
                (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (0 : ℝ))
        simpa [f₂, γ] using hd.hasDerivAt
      rw [show (3 : ℕ) = 1 + 2 from rfl, iteratedDeriv_succ', iteratedDeriv_succ',
        iteratedDeriv_one, hd1, hd2, hd3.deriv]
    rw [← hι]; exact hg3_eq
  have hgxx_1 : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 = 1 := by
    have := hxx3; rw [hh11_0, mul_zero, add_zero] at this; exact this
  have hψ3_val :
      iteratedDeriv 3 (fun y ↦
        tailReducedPsi 3 net6W2 g h 0 3 net6V net6V (by decide) hg3 hh3 hdiff contDiffAt_const
          rfl hcond_f hh1_f rootMultiplicity_net6W2_three net6V_ne_zero net6V_mulVec net6V_ne_zero
          net6V_transpose_mulVec (0, y)) 0 = 3 / 4 := by
    have hdiff' : IsDiffusive h := hdiff
    have hh1' : deriv (fun u ↦ h (u, 0, 0)) 0 = 1 := hh1
    have hj :
        iteratedDeriv 3 (fun y ↦
          tailReducedPsi 3 net6W2 g h 0 3 net6V net6V (by decide) hg3 hh3 hdiff'
            contDiffAt_const rfl hcond_f hh1_f rootMultiplicity_net6W2_three net6V_ne_zero
            net6V_mulVec net6V_ne_zero net6V_transpose_mulVec (0, y)) 0 =
          (2 * fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (0, 0) (1, 0) (1, 0) (1, 0) *
              deriv (fun u ↦ h (u, 0, 0)) 0 +
            6 * deriv (fun u ↦ h (u, 0, 0)) 0 *
              fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0) (1, 0, 0) (1, 0, 0) (1, 0, 0) +
            12 * deriv (fun u ↦ h (u, 0, 0)) 0 *
              fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0) (1, 0, 0) (0, 1, 0) (0, 1, 0) +
            3 * iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 ^ 2 +
            12 * iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 -
            6 * iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 *
              fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) +
            9 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ^ 2 -
            30 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 *
              fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) -
            24 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) ^ 2) /
          (4 * deriv (fun u ↦ h (u, 0, 0)) 0) :=
      (net6_psi_jets_and_triv (b_c := 0) hdiff' hg3 hh3
        (Eventually.of_forall fun _ ↦ by simp [g]) contDiffAt_const rfl hcond_f hh1_f).2.2.2.2
    rw [hj, hh2_0, hh3_0, hh11_0, hg3_0, hgxx_1, hh1']
    norm_num
  refine ⟨hdiff, hcond, hh1, hxx3, hxlam3, ⟨hg3, hh3, hcond_f, hh1_f, hψ3_val⟩,
    fun lam hlam x₄ x₅ hne hz ↦ ?_, fun lam hlam ↦ ?_, ?_⟩
  · have h0 : (-3 + lam) * x₄ + x₄ ^ 2 / 2 + x₄ + (x₄ - x₅) = 0 := by
      simpa [tailSystem_apply, Fin.sum_univ_two, net6W2_apply, g, h] using congrFun hz 0
    have h1 : (-3 + lam) * x₅ + x₅ ^ 2 / 2 + x₅ + (x₅ - x₄) = 0 := by
      simpa [tailSystem_apply, Fin.sum_univ_two, net6W2_apply, g, h] using congrFun hz 1
    have hdiff_eq : (x₄ - x₅) * (lam + (x₄ + x₅) / 2) = 0 := by linear_combination h0 - h1
    have hsum_val : (x₄ + x₅) / 2 = -lam := by
      linarith [(mul_eq_zero.mp hdiff_eq).resolve_left (sub_ne_zero.mpr hne)]
    have hsum_eq : (-2 + lam) * (x₄ + x₅) + (x₄ ^ 2 + x₅ ^ 2) / 2 = 0 := by
      linear_combination h0 + h1
    have hsq : (x₄ - x₅) ^ 2 = 4 * lam * (lam - 4) := by
      linear_combination 4 * hsum_eq + (-2 * (x₄ + x₅) - 4 * lam + 16) * hsum_val
    nlinarith [sq_nonneg (x₄ - x₅), hlam.1, hlam.2]
  · intro d
    have hsq_pos : 0 ≤ 4 * lam * (lam - 4) := by nlinarith [hlam.1, hlam.2]
    have hd_sq : d ^ 2 = 4 * lam * (lam - 4) := Real.sq_sqrt hsq_pos
    have hpt (e : ℝ) (he : e ^ 2 = 4 * lam * (lam - 4)) :
        tailSystem net6W2 g h (0, ![-lam + e / 2, -lam - e / 2], lam) = 0 := by
      ext j; fin_cases j
      · have hval : (-3 + lam) * (-lam + e / 2) + (-lam + e / 2) ^ 2 / 2 + (-lam + e / 2) +
            ((-lam + e / 2) - (-lam - e / 2)) = 0 := by linear_combination (1 / 8 : ℝ) * he
        simpa [tailSystem_apply, Fin.sum_univ_two, net6W2_apply, g, h] using hval
      · have hval : (-3 + lam) * (-lam - e / 2) + (-lam - e / 2) ^ 2 / 2 + (-lam - e / 2) +
            ((-lam - e / 2) - (-lam + e / 2)) = 0 := by linear_combination (1 / 8 : ℝ) * he
        simpa [tailSystem_apply, Fin.sum_univ_two, net6W2_apply, g, h] using hval
    refine ⟨hpt d hd_sq, ?_⟩
    have hneg := hpt (-d) (by rw [neg_sq]; exact hd_sq)
    rwa [show (![-lam - d / 2, -lam + d / 2] : Fin 2 → ℝ) = ![-lam + -d / 2, -lam - -d / 2] by
      ext j; fin_cases j <;> simp <;> ring]
  · have hh1' : deriv (fun u ↦ h (u, 0, 0)) 0 = 1 := hh1
    obtain ⟨δ, D₂, B, hδ, hD₂, _, _, hB_Ioo, hB_dist, _, _, hB_lin⟩ :=
      exists_net6_eleven_plus_one_branches hdiff hg4 hh4 (Eventually.of_forall fun _ ↦ by simp [g])
        hcond (by rw [hh1']; exact one_ne_zero) (by rw [hxx3]; exact one_ne_zero)
        (by rw [hxlam3]; exact one_ne_zero) (by
          rw [hg3_0, hh2_0, hh3_0, hh11_0, hgxx_1, hh1']; norm_num)
    exact ⟨δ, D₂, B, hδ, hD₂, hB_Ioo, hB_dist, hB_lin⟩

end Net6Main

end Papers.arxiv_2311_13506
