module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oleg N. German, "An analogue of Mahler's transference theorem for multiplicative Diophantine
approximation", arXiv:2301.01646 (2023-01-04), https://arxiv.org/abs/2301.01646. Original paper
copyright (c) 2023 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2301_01646.MultiplicativeMahler

import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Multiplicative Transference Inequality

This module formalizes Section 4 of Oleg N. German's *An analogue of Mahler's transference theorem
for multiplicative Diophantine approximation* (`arXiv:2301.01646v1`), deriving German's Dyson-like
multiplicative transference inequality from `mult_mahler_transference`.

## Main declarations

* `multPrimalFamily`, `multPrimalFamily_def`, `mem_multPrimalFamily`, `multDualFamily`,
  `multDualFamily_def`, `mem_multDualFamily`: the primal and dual parallelepiped families
  $\mathcal{F}(t, \gamma)$ and $\mathcal{G}(s, \delta)$ in `EuclideanSpace ℝ (Fin m ⊕ Fin n)`.
* `vecPiPrime_le_and_vecPi_le_of_mem_multPrimalFamily`, `exists_mem_multPrimalFamily_superset`,
  `vecPi_le_and_vecPiPrime_le_of_mem_multDualFamily`, `exists_mem_multDualFamily_superset`:
  both directions of the box-inclusion equivalences for $\mathcal{F}$ and $\mathcal{G}$.
* `multDiophantineExponent_eq_iSup_multPrimalFamily`,
  `multDiophantineExponent_transpose_eq_iSup_multDualFamily`: repaired parallelepiped-lattice
  characterizations of $\omega_\times(\Theta)$ and $\omega_\times(\Theta^\intercal)$.
* `dupSqrtTwoCol`, `dupSqrtTwoCol_apply`, `multDiophantineExponent_dupSqrtTwoCol`,
  `multDiophantineExponent_transpose_dupSqrtTwoCol`,
  `omega_mult_primal_unrestricted_counterexample`,
  `omega_mult_dual_unrestricted_counterexample`, `not_vecPiPrime_le_norm_int_zero`:
  counterexamples to the unprojected suprema and the zero-vector bound $\Pi'(0) \le \|0\|_\infty$.
* `pseudocompound_mem_multDualFamily_props`: pseudocompound inversion for
  $\mathcal{P}(\lambda^\ast, \mu^\ast) \in \mathcal{G}(s, \delta)$.
* `mult_dyson_transference_transpose_le`, `mult_dyson_transference`,
  `mult_dyson_transference_witness`: German's multiplicative transference inequality for all
  $m, n \ge 1$ with $m + n \ge 3$, plus equality and strict-inequality witnesses.

## Source correspondence

Corresponds to Section 4 of `arXiv:2301.01646v1` (`main.tex` lines 533–599):
`\mathcal{F}(t, \gamma)` and `\mathcal{G}(s, \delta)` (`main.tex` lines 537–549),
`\eqref{eq:lambda_mu_for_omega_mult}` and `\eqref{eq:lambda_mu_for_omega_mult_transpose}` (lines
550–562), `\eqref{eq:omega_mult_vs_parallelepipeds}` (lines 563–576), pseudocompound inversion
(lines 577–580), and `\eqref{eq:german_multiplicative_dysonlike}` (lines 581–598).

## Formalization Notes

* Unprojected lattice-point condition in `\eqref{eq:omega_mult_vs_parallelepipeds}` (`main.tex`
  lines 565 and 570): anisotropic boxes in $\mathcal{F}(t, \gamma)$ ($n \ge 2$) and
  $\mathcal{G}(s, \delta)$ ($m \ge 2$) can assign weight $1$ to one error coordinate while
  shrinking another, admitting axis vectors $(0, e_i) \in \Lambda(\Theta)$ and
  $(e_j, 0) \in \Lambda^\ast(\Theta)$. Both unrestricted suprema equal $\top$ even when
  $\omega_\times(\Theta) = 1$ or $\omega_\times(\Theta^\intercal) = 1$
  (`omega_mult_primal_unrestricted_counterexample`,
  `omega_mult_dual_unrestricted_counterexample`). Requiring a nonzero variable block
  ($\exists j,\ z(\mathrm{inl}\,j) \neq 0$, resp. $\exists i,\ w(\mathrm{inr}\,i) \neq 0$)
  restores exact equality.
* Zero-vector boundary for $\Pi'(z) \le |z|$ on $\mathbb{Z}^k$ (`main.tex` line 224): at $z = 0$
  with $k > 0$, $\Pi'(0) = 1 > 0 = \|0\|_\infty$ (`not_vecPiPrime_le_norm_int_zero`).
* Typographic slip (`main.tex` line 595): the dual-to-primal display prints
  $\omega_\times(m\Theta^\intercal) + m - 1$ instead of
  $m\,\omega_\times(\Theta^\intercal) + m - 1$.
-/

open Set
open scoped ENNReal BigOperators Pointwise Matrix

public section

namespace Papers.arxiv_2301_01646

/-! ### 1. Multiplicative Parallelepiped Families and Inclusion Equivalences -/

/-- The primal multiplicative family $\mathcal{F}(t, \gamma)$ of coordinate parallelepipeds
$\mathcal{P}(\lambda, \mu) \subseteq \mathbb{R}^{m+n}$ with strictly positive weights satisfying
$\Pi(\lambda) = t$, $\Pi(\mu) = t^{-\gamma}$, and $\lambda_j \ge 1$ for all $j$. -/
def multPrimalFamily {m n : ℕ} (t γ : ℝ) : Set (Set (EuclideanSpace ℝ (Fin m ⊕ Fin n))) :=
  {P | ∃ (lam : Fin m → ℝ) (mu : Fin n → ℝ), (∀ j, 0 < lam j) ∧ (∀ i, 0 < mu i) ∧
    vecPi lam = t ∧ vecPi mu = t ^ (-γ) ∧ (∀ j, 1 ≤ lam j) ∧ P = multBox lam mu}

/-- Definitional unfolding of `multPrimalFamily`. -/
theorem multPrimalFamily_def {m n : ℕ} (t γ : ℝ) :
    multPrimalFamily (m := m) (n := n) t γ =
      {P | ∃ (lam : Fin m → ℝ) (mu : Fin n → ℝ), (∀ j, 0 < lam j) ∧ (∀ i, 0 < mu i) ∧
        vecPi lam = t ∧ vecPi mu = t ^ (-γ) ∧ (∀ j, 1 ≤ lam j) ∧ P = multBox lam mu} :=
  (rfl)

/-- Membership criterion for `multPrimalFamily`. -/
@[simp, grind =]
theorem mem_multPrimalFamily {m n : ℕ} {t γ : ℝ} {P : Set (EuclideanSpace ℝ (Fin m ⊕ Fin n))} :
    P ∈ multPrimalFamily t γ ↔
      ∃ (lam : Fin m → ℝ) (mu : Fin n → ℝ), (∀ j, 0 < lam j) ∧ (∀ i, 0 < mu i) ∧
        vecPi lam = t ∧ vecPi mu = t ^ (-γ) ∧ (∀ j, 1 ≤ lam j) ∧ P = multBox lam mu :=
  Iff.rfl

/-- The dual multiplicative family $\mathcal{G}(s, \delta)$ of coordinate parallelepipeds
$\mathcal{P}(\lambda, \mu) \subseteq \mathbb{R}^{m+n}$ with strictly positive weights satisfying
$\Pi(\lambda) = s^{-\delta}$, $\Pi(\mu) = s$, and $\mu_i \ge 1$ for all $i$. -/
def multDualFamily {m n : ℕ} (s δ : ℝ) : Set (Set (EuclideanSpace ℝ (Fin m ⊕ Fin n))) :=
  {P | ∃ (lam : Fin m → ℝ) (mu : Fin n → ℝ), (∀ j, 0 < lam j) ∧ (∀ i, 0 < mu i) ∧
    vecPi lam = s ^ (-δ) ∧ vecPi mu = s ∧ (∀ i, 1 ≤ mu i) ∧ P = multBox lam mu}

/-- Definitional unfolding of `multDualFamily`. -/
theorem multDualFamily_def {m n : ℕ} (s δ : ℝ) :
    multDualFamily (m := m) (n := n) s δ =
      {P | ∃ (lam : Fin m → ℝ) (mu : Fin n → ℝ), (∀ j, 0 < lam j) ∧ (∀ i, 0 < mu i) ∧
        vecPi lam = s ^ (-δ) ∧ vecPi mu = s ∧ (∀ i, 1 ≤ mu i) ∧ P = multBox lam mu} :=
  (rfl)

/-- Membership criterion for `multDualFamily`. -/
@[simp, grind =]
theorem mem_multDualFamily {m n : ℕ} {s δ : ℝ} {P : Set (EuclideanSpace ℝ (Fin m ⊕ Fin n))} :
    P ∈ multDualFamily s δ ↔
      ∃ (lam : Fin m → ℝ) (mu : Fin n → ℝ), (∀ j, 0 < lam j) ∧ (∀ i, 0 < mu i) ∧
        vecPi lam = s ^ (-δ) ∧ vecPi mu = s ∧ (∀ i, 1 ≤ mu i) ∧ P = multBox lam mu :=
  Iff.rfl

private lemma multBox_le_of_subset {m n : ℕ} {lam₁ lam₂ : Fin m → ℝ} {mu₁ mu₂ : Fin n → ℝ}
    (hlam₁ : ∀ j, 0 ≤ lam₁ j) (hmu₁ : ∀ i, 0 ≤ mu₁ i)
    (hsub : multBox lam₁ mu₁ ⊆ multBox lam₂ mu₂) :
    (∀ j, lam₁ j ≤ lam₂ j) ∧ (∀ i, mu₁ i ≤ mu₂ i) := by
  classical
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · let v : EuclideanSpace ℝ (Fin m ⊕ Fin n) := WithLp.toLp 2 (Sum.elim (Pi.single j (lam₁ j)) 0)
    have hv : v ∈ multBox lam₁ mu₁ := mem_multBox.2 ⟨fun j' ↦ by
      by_cases hjj : j' = j
      · subst hjj; simp [v, abs_of_nonneg (hlam₁ j')]
      · simp [v, Pi.single_eq_of_ne hjj, hlam₁ j'], fun i ↦ by simpa [v] using hmu₁ i⟩
    simpa [v, abs_of_nonneg (hlam₁ j)] using (mem_multBox.1 (hsub hv)).1 j
  · let v : EuclideanSpace ℝ (Fin m ⊕ Fin n) := WithLp.toLp 2 (Sum.elim 0 (Pi.single i (mu₁ i)))
    have hv : v ∈ multBox lam₁ mu₁ := mem_multBox.2 ⟨fun j ↦ by simpa [v] using hlam₁ j,
      fun i' ↦ by
        by_cases hii : i' = i
        · subst hii; simp [v, abs_of_nonneg (hmu₁ i')]
        · simp [v, Pi.single_eq_of_ne hii, hmu₁ i']⟩
    simpa [v, abs_of_nonneg (hmu₁ i)] using (mem_multBox.1 (hsub hv)).2 i

private lemma multBox_inj {m n : ℕ} {lam₁ lam₂ : Fin m → ℝ} {mu₁ mu₂ : Fin n → ℝ}
    (hlam₁ : ∀ j, 0 ≤ lam₁ j) (hmu₁ : ∀ i, 0 ≤ mu₁ i)
    (hlam₂ : ∀ j, 0 ≤ lam₂ j) (hmu₂ : ∀ i, 0 ≤ mu₂ i) (h : multBox lam₁ mu₁ = multBox lam₂ mu₂) :
    lam₁ = lam₂ ∧ mu₁ = mu₂ :=
  let h12 := multBox_le_of_subset hlam₁ hmu₁ h.subset
  let h21 := multBox_le_of_subset hlam₂ hmu₂ h.symm.subset
  ⟨funext fun j ↦ le_antisymm (h12.1 j) (h21.1 j),
    funext fun i ↦ le_antisymm (h12.2 i) (h21.2 i)⟩

private lemma exists_one_le_vecPi_eq {k : ℕ} (hk : 0 < k) {u : Fin k → ℝ} {t : ℝ}
    (hu : ∀ i, 0 ≤ u i) (ht : vecPiPrime u ≤ t) :
    ∃ u' : Fin k → ℝ, (∀ i, 1 ≤ u' i) ∧ vecPi u' = t ∧ ∀ i, u i ≤ u' i := by
  have hpi_pos : 0 < vecPiPrime u := zero_lt_one.trans_le (one_le_vecPiPrime u)
  set a : ℝ := t / vecPiPrime u
  have ha_ge : 1 ≤ a := (one_le_div hpi_pos).2 ht
  refine ⟨fun i ↦ a * max 1 (u i), fun i ↦ (le_max_left 1 (u i)).trans
      (le_mul_of_one_le_left (zero_le_one.trans (le_max_left 1 _)) ha_ge), ?_,
    fun i ↦ (le_max_right 1 (u i)).trans
      (le_mul_of_one_le_left (zero_le_one.trans (le_max_left 1 _)) ha_ge)⟩
  have hmax : vecPi (fun i ↦ max 1 (u i)) = vecPiPrime u := by
    simp only [vecPi_def, vecPiPrime_def]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [abs_of_nonneg (zero_le_one.trans (le_max_left 1 _)), abs_of_nonneg (hu i)]
  rw [show (fun i ↦ a * max 1 (u i)) = a • (fun i ↦ max 1 (u i)) from rfl,
    vecPi_smul_of_nonneg hk (zero_le_one.trans ha_ge), hmax]
  exact div_mul_cancel₀ t hpi_pos.ne'

private lemma exists_pos_vecPi_eq {k : ℕ} (hk : 0 < k) {v : Fin k → ℝ} {r : ℝ}
    (hv : ∀ i, 0 ≤ v i) (hr : 0 < r) (hvr : vecPi v ≤ r) :
    ∃ v' : Fin k → ℝ, (∀ i, 0 < v' i) ∧ vecPi v' = r ∧ ∀ i, v i ≤ v' i := by
  classical
  by_cases hpos : ∀ i, 0 < v i
  · have hpi_pos : 0 < vecPi v := vecPi_pos_iff.2 fun i ↦ (hpos i).ne'
    set b : ℝ := r / vecPi v
    have hb_ge : 1 ≤ b := (one_le_div hpi_pos).2 hvr
    refine ⟨fun i ↦ b * v i, fun i ↦ mul_pos (zero_lt_one.trans_le hb_ge) (hpos i), ?_,
      fun i ↦ le_mul_of_one_le_left (hv i) hb_ge⟩
    rw [show (fun i ↦ b * v i) = b • v from rfl,
      vecPi_smul_of_nonneg hk (zero_le_one.trans hb_ge) v]
    exact div_mul_cancel₀ r hpi_pos.ne'
  · push Not at hpos; obtain ⟨i₀, hi₀⟩ := hpos
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    set M : ℝ := 1 + Finset.univ.sup' hne v
    have hM_pos : 0 < M := by linarith [(hv i₀).trans (Finset.le_sup' v (Finset.mem_univ i₀))]
    let v' : Fin k → ℝ := fun i ↦ if i = i₀ then r ^ k / M ^ (k - 1) else M
    have hv'_pos : ∀ i, 0 < v' i := fun i ↦ by
      dsimp only [v']; split_ifs
      · exact div_pos (pow_pos hr k) (pow_pos hM_pos (k - 1))
      · exact hM_pos
    refine ⟨v', hv'_pos, ?_, fun i ↦ ?_⟩
    · have hprod : ∏ i : Fin k, v' i = r ^ k := by
        rw [← Finset.mul_prod_erase Finset.univ v' (Finset.mem_univ i₀)]
        have hcongr : ∏ i ∈ Finset.univ.erase i₀, v' i = ∏ _i ∈ Finset.univ.erase i₀, M :=
          Finset.prod_congr rfl fun i hi ↦ by simp [v', (Finset.mem_erase.1 hi).1]
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin]
        simp only [v', ↓reduceIte]
        exact div_mul_cancel₀ (r ^ k) (pow_ne_zero (k - 1) hM_pos.ne')
      rw [vecPi_eq_prod_rpow,
        show (∏ i : Fin k, |v' i|) = r ^ k by simpa only [abs_of_pos (hv'_pos _)] using hprod,
        ← Real.rpow_natCast, ← Real.rpow_mul hr.le,
        mul_one_div_cancel (Nat.cast_ne_zero.2 hk.ne'), Real.rpow_one]
    · dsimp only [v']; split_ifs with hi
      · have hi₀_eq : v i = 0 := hi ▸ le_antisymm hi₀ (hv i₀)
        rw [hi₀_eq]; exact (div_pos (pow_pos hr k) (pow_pos hM_pos (k - 1))).le
      · linarith [Finset.le_sup' v (Finset.mem_univ i)]

/-- Every coordinate parallelepiped $\mathcal{P}(\lambda, \mu) \in \mathcal{F}(t, \gamma)$ with
nonnegative weights satisfies $\Pi'(\lambda) \le t$ and $\Pi(\mu) \le t^{-\gamma}$. -/
theorem vecPiPrime_le_and_vecPi_le_of_mem_multPrimalFamily {m n : ℕ} {t γ : ℝ}
    {lam : Fin m → ℝ} {mu : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hmu : ∀ i, 0 ≤ mu i)
    (hmem : multBox lam mu ∈ multPrimalFamily t γ) :
    vecPiPrime lam ≤ t ∧ vecPi mu ≤ t ^ (-γ) := by
  obtain ⟨lam', mu', hlam', hmu', hpi_lam, hpi_mu, hone, heq⟩ := mem_multPrimalFamily.1 hmem
  obtain ⟨rfl, rfl⟩ := multBox_inj hlam hmu (fun j ↦ (hlam' j).le) (fun i ↦ (hmu' i).le) heq
  rw [vecPiPrime_eq_vecPi_of_one_le fun j ↦ by rw [abs_of_pos (hlam' j)]; exact hone j,
    hpi_lam, hpi_mu]
  exact ⟨le_rfl, le_rfl⟩

/-- Every coordinate parallelepiped $\mathcal{P}(\lambda, \mu)$ with nonnegative weights
satisfying $\Pi'(\lambda) \le t$ and $\Pi(\mu) \le t^{-\gamma}$ is contained in a parallelepiped
$\mathcal{P}(\lambda', \mu') \in \mathcal{F}(t, \gamma)$. -/
theorem exists_mem_multPrimalFamily_superset {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {t γ : ℝ}
    {lam : Fin m → ℝ} {mu : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hmu : ∀ i, 0 ≤ mu i)
    (ht : vecPiPrime lam ≤ t) (hγ : vecPi mu ≤ t ^ (-γ)) :
    ∃ (lam' : Fin m → ℝ) (mu' : Fin n → ℝ),
      multBox lam' mu' ∈ multPrimalFamily t γ ∧ multBox lam mu ⊆ multBox lam' mu' := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ((one_le_vecPiPrime lam).trans ht)
  obtain ⟨lam', hlam'_one, hlam'_pi, hlam_le⟩ := exists_one_le_vecPi_eq hm hlam ht
  obtain ⟨mu', hmu'_pos, hmu'_pi, hmu_le⟩ :=
    exists_pos_vecPi_eq hn hmu (Real.rpow_pos_of_pos ht_pos (-γ)) hγ
  exact ⟨lam', mu', mem_multPrimalFamily.2 ⟨lam', mu', fun j ↦ zero_lt_one.trans_le (hlam'_one j),
    hmu'_pos, hlam'_pi, hmu'_pi, hlam'_one, rfl⟩, multBox_mono hlam_le hmu_le⟩

/-- Every coordinate parallelepiped $\mathcal{P}(\lambda, \mu) \in \mathcal{G}(s, \delta)$ with
nonnegative weights satisfies $\Pi(\lambda) \le s^{-\delta}$ and $\Pi'(\mu) \le s$. -/
theorem vecPi_le_and_vecPiPrime_le_of_mem_multDualFamily {m n : ℕ} {s δ : ℝ}
    {lam : Fin m → ℝ} {mu : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hmu : ∀ i, 0 ≤ mu i)
    (hmem : multBox lam mu ∈ multDualFamily s δ) :
    vecPi lam ≤ s ^ (-δ) ∧ vecPiPrime mu ≤ s := by
  obtain ⟨lam', mu', hlam', hmu', hpi_lam, hpi_mu, hone, heq⟩ := mem_multDualFamily.1 hmem
  obtain ⟨rfl, rfl⟩ := multBox_inj hlam hmu (fun j ↦ (hlam' j).le) (fun i ↦ (hmu' i).le) heq
  rw [vecPiPrime_eq_vecPi_of_one_le fun i ↦ by rw [abs_of_pos (hmu' i)]; exact hone i,
    hpi_lam, hpi_mu]
  exact ⟨le_rfl, le_rfl⟩

/-- Every coordinate parallelepiped $\mathcal{P}(\lambda, \mu)$ with nonnegative weights
satisfying $\Pi(\lambda) \le s^{-\delta}$ and $\Pi'(\mu) \le s$ is contained in a parallelepiped
$\mathcal{P}(\lambda', \mu') \in \mathcal{G}(s, \delta)$. -/
theorem exists_mem_multDualFamily_superset {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {s δ : ℝ}
    {lam : Fin m → ℝ} {mu : Fin n → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hmu : ∀ i, 0 ≤ mu i)
    (hδ : vecPi lam ≤ s ^ (-δ)) (hs : vecPiPrime mu ≤ s) :
    ∃ (lam' : Fin m → ℝ) (mu' : Fin n → ℝ),
      multBox lam' mu' ∈ multDualFamily s δ ∧ multBox lam mu ⊆ multBox lam' mu' := by
  have hs_pos : 0 < s := zero_lt_one.trans_le ((one_le_vecPiPrime mu).trans hs)
  obtain ⟨lam', hlam'_pos, hlam'_pi, hlam_le⟩ :=
    exists_pos_vecPi_eq hm hlam (Real.rpow_pos_of_pos hs_pos (-δ)) hδ
  obtain ⟨mu', hmu'_one, hmu'_pi, hmu_le⟩ := exists_one_le_vecPi_eq hn hmu hs
  exact ⟨lam', mu', mem_multDualFamily.2 ⟨lam', mu', hlam'_pos,
    fun i ↦ zero_lt_one.trans_le (hmu'_one i), hlam'_pi, hmu'_pi, hmu'_one, rfl⟩,
    multBox_mono hlam_le hmu_le⟩

/-! ### 2. Parallelepiped-Lattice Characterizations of $\omega_\times(\Theta)$ and
$\omega_\times(\Theta^\intercal)$ -/

private lemma multDiophantineApproximationBound_div {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Θ : Matrix (Fin n) (Fin m) ℝ) : multDiophantineApproximationBound Θ ((m : ℝ) / n) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [multDiophantineApproximationBound_def]; intro t₀
  set t : ℝ := max t₀ 1 + 1
  have ht₁ : 1 < t := by simp only [t]; linarith [le_max_right t₀ 1]
  have htpos : 0 < t := zero_lt_one.trans ht₁
  obtain ⟨x, y, hx, hxt, hyt⟩ := Θ.dirichlet_linearForms ht₁
  refine ⟨t, by simp only [t]; linarith [le_max_left t₀ 1], x, y, hx, ?_, ?_⟩
  · calc vecPiPrime (fun j ↦ (x j : ℝ))
        ≤ vecPiPrime (fun _ : Fin m ↦ t) :=
          vecPiPrime_mono fun j ↦ by rw [abs_of_pos htpos]; exact hxt j
      _ = vecPi (fun _ : Fin m ↦ t) :=
          vecPiPrime_eq_vecPi_of_one_le fun _ ↦ by rw [abs_of_pos htpos]; exact ht₁.le
      _ = t := by rw [vecPi_const hm, abs_of_pos htpos]
  · have hpow : 0 ≤ t ^ (-((m : ℝ) / n)) := Real.rpow_nonneg htpos.le _
    calc vecPi (fun i ↦ ∑ j, Θ i j * x j - y i)
        ≤ vecPi (fun _ : Fin n ↦ t ^ (-((m : ℝ) / n))) := vecPi_mono fun i ↦ by
          rw [abs_of_nonneg hpow]; simpa [Fintype.card_fin, neg_div] using hyt i
      _ = t ^ (-((m : ℝ) / n)) := by rw [vecPi_const hn, abs_of_nonneg hpow]

private lemma exists_multPrimalFamily_of_multDiophantineApproximationBound {n m : ℕ}
    (hm : 0 < m) (hn : 0 < n) {Θ : Matrix (Fin n) (Fin m) ℝ} {γ : ℝ}
    (hγ : multDiophantineApproximationBound Θ γ) :
    ∀ t₀ : ℝ, ∃ t > t₀, ∃ P ∈ multPrimalFamily (m := m) (n := n) t γ,
      ∃ z ∈ P ∩ primalLattice Θ, ∃ j : Fin m, z (Sum.inl j) ≠ 0 := by
  rw [multDiophantineApproximationBound_def] at hγ; intro t₀
  obtain ⟨t, ht₀, x, y, hx, hxt, hyt⟩ := hγ t₀
  let lam : Fin m → ℝ := fun j ↦ |(x j : ℝ)|
  let mu : Fin n → ℝ := fun i ↦ |∑ j, Θ i j * x j - y i|
  obtain ⟨lam', mu', hmem, hsub⟩ := exists_mem_multPrimalFamily_superset (t := t) (γ := γ) hm hn
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (by rwa [vecPiPrime_abs]) (by rwa [vecPi_abs])
  let z : EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    WithLp.toLp 2 (Sum.elim (fun j ↦ (x j : ℝ)) (fun i ↦ (y i : ℝ) - ∑ j, Θ i j * x j))
  have hz_box : z ∈ multBox lam mu :=
    mem_multBox.2 ⟨fun j ↦ by simp [z, lam], fun i ↦ by simp [z, mu, abs_sub_comm]⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hx
  exact ⟨t, ht₀, multBox lam' mu', hmem, z,
    ⟨hsub hz_box, mem_primalLattice_iff.2 ⟨x, y, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩,
    j₀, by simpa [z] using hj₀⟩

private lemma multDiophantineApproximationBound_of_multPrimalFamily {n m : ℕ}
    {Θ : Matrix (Fin n) (Fin m) ℝ} {γ : ℝ}
    (hbox : ∀ t₀ : ℝ, ∃ t > t₀, ∃ P ∈ multPrimalFamily (m := m) (n := n) t γ,
      ∃ z ∈ P ∩ primalLattice Θ, ∃ j : Fin m, z (Sum.inl j) ≠ 0) :
    multDiophantineApproximationBound Θ γ := by
  rw [multDiophantineApproximationBound_def]; intro t₀
  obtain ⟨t, ht₀, P, hP, z, ⟨hzP, hz_lat⟩, ⟨j₀, hj₀⟩⟩ := hbox t₀
  obtain ⟨lam, mu, hlam, hmu, hpi_lam, hpi_mu, hone, rfl⟩ := mem_multPrimalFamily.1 hP
  rw [mem_multBox] at hzP; rw [SetLike.mem_coe, mem_primalLattice_iff] at hz_lat
  obtain ⟨x, y, hzx, hzy⟩ := hz_lat
  refine ⟨t, ht₀, x, y, fun h0 ↦ hj₀ (by simp [hzx j₀, h0]), ?_, ?_⟩
  · calc vecPiPrime (fun j ↦ (x j : ℝ))
        ≤ vecPiPrime lam := vecPiPrime_mono fun j ↦ by
          rw [← hzx j, abs_of_pos (hlam j)]; exact hzP.1 j
      _ = vecPi lam := vecPiPrime_eq_vecPi_of_one_le fun j ↦ by
          rw [abs_of_pos (hlam j)]; exact hone j
      _ = t := hpi_lam
  · calc vecPi (fun i ↦ ∑ j, Θ i j * x j - y i)
        ≤ vecPi mu := vecPi_mono fun i ↦ by
          rw [abs_sub_comm, ← hzy i, abs_of_pos (hmu i)]; exact hzP.2 i
      _ = t ^ (-γ) := hpi_mu

private lemma exists_multDualFamily_of_multDiophantineApproximationBound {n m : ℕ}
    (hm : 0 < m) (hn : 0 < n) {Θ : Matrix (Fin n) (Fin m) ℝ} {δ : ℝ}
    (hδ : multDiophantineApproximationBound Θᵀ δ) :
    ∀ s₀ : ℝ, ∃ s > s₀, ∃ P ∈ multDualFamily (m := m) (n := n) s δ,
      ∃ w ∈ P ∩ dualLattice Θ, ∃ i : Fin n, w (Sum.inr i) ≠ 0 := by
  rw [multDiophantineApproximationBound_def] at hδ; intro s₀
  obtain ⟨s, hs₀, y, x, hy, hys, hxs⟩ := hδ s₀
  let lam : Fin m → ℝ := fun j ↦ |∑ i, Θᵀ j i * y i - x j|
  let mu : Fin n → ℝ := fun i ↦ |(y i : ℝ)|
  obtain ⟨lam', mu', hmem, hsub⟩ := exists_mem_multDualFamily_superset (s := s) (δ := δ) hm hn
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (by rwa [vecPi_abs]) (by rwa [vecPiPrime_abs])
  let w : EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    WithLp.toLp 2 (Sum.elim (fun j ↦ ((-x) j : ℝ) + ∑ i, Θᵀ j i * y i) (fun i ↦ (y i : ℝ)))
  have hw_box : w ∈ multBox lam mu := mem_multBox.2
    ⟨fun j ↦ by simp [w, lam, sub_eq_add_neg, add_comm], fun i ↦ by simp [w, mu]⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hy
  exact ⟨s, hs₀, multBox lam' mu', hmem, w,
    ⟨hsub hw_box, mem_dualLattice_iff.2 ⟨-x, y, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩,
    i₀, by simpa [w] using hi₀⟩

private lemma multDiophantineApproximationBound_of_multDualFamily {n m : ℕ}
    {Θ : Matrix (Fin n) (Fin m) ℝ} {δ : ℝ}
    (hbox : ∀ s₀ : ℝ, ∃ s > s₀, ∃ P ∈ multDualFamily (m := m) (n := n) s δ,
      ∃ w ∈ P ∩ dualLattice Θ, ∃ i : Fin n, w (Sum.inr i) ≠ 0) :
    multDiophantineApproximationBound Θᵀ δ := by
  rw [multDiophantineApproximationBound_def]; intro s₀
  obtain ⟨s, hs₀, P, hP, w, ⟨hwP, hw_lat⟩, ⟨i₀, hi₀⟩⟩ := hbox s₀
  obtain ⟨lam, mu, hlam, hmu, hpi_lam, hpi_mu, hone, rfl⟩ := mem_multDualFamily.1 hP
  rw [mem_multBox] at hwP; rw [SetLike.mem_coe, mem_dualLattice_iff] at hw_lat
  obtain ⟨x, y, hwx, hwy⟩ := hw_lat
  refine ⟨s, hs₀, y, -x, fun h0 ↦ hi₀ (by simp [hwy i₀, h0]), ?_, ?_⟩
  · calc vecPiPrime (fun i ↦ (y i : ℝ))
        ≤ vecPiPrime mu := vecPiPrime_mono fun i ↦ by
          rw [← hwy i, abs_of_pos (hmu i)]; exact hwP.2 i
      _ = vecPi mu := vecPiPrime_eq_vecPi_of_one_le fun i ↦ by
          rw [abs_of_pos (hmu i)]; exact hone i
      _ = s := hpi_mu
  · calc vecPi (fun j ↦ ∑ i, Θᵀ j i * y i - ((-x) j : ℝ))
        ≤ vecPi lam := vecPi_mono fun j ↦ by
          have heq : ∑ i, Θᵀ j i * y i - ((-x) j : ℝ) = w (Sum.inl j) := by
            rw [hwx j]; simp [sub_eq_add_neg, add_comm]
          rw [heq, abs_of_pos (hlam j)]; exact hwP.1 j
      _ = s ^ (-δ) := hpi_lam

/-- Parallelepiped-lattice characterization of the multiplicative Diophantine exponent
$\omega_\times(\Theta)$ using the primal family $\mathcal{F}(t, \gamma)$ and primal lattice
points with nonzero `Fin m` block. -/
theorem multDiophantineExponent_eq_iSup_multPrimalFamily {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Θ : Matrix (Fin n) (Fin m) ℝ) :
    multDiophantineExponent Θ =
      ⨆ (γ : ℝ) (_ : (m : ℝ) / n ≤ γ ∧
        ∀ t₀ : ℝ, ∃ t > t₀, ∃ P ∈ multPrimalFamily (m := m) (n := n) t γ,
          ∃ z ∈ P ∩ primalLattice Θ, ∃ j : Fin m, z (Sum.inl j) ≠ 0),
        ENNReal.ofReal γ := by
  refine le_antisymm ?_ (iSup₂_le fun γ ⟨_, hbox⟩ ↦
    le_multDiophantineExponent (multDiophantineApproximationBound_of_multPrimalFamily hbox))
  refine multDiophantineExponent_le_iff.2 fun γ hγ ↦ ?_
  rcases le_or_gt ((m : ℝ) / n) γ with hge | hlt
  · exact le_iSup_of_le γ (le_iSup_of_le
      ⟨hge, exists_multPrimalFamily_of_multDiophantineApproximationBound hm hn hγ⟩ le_rfl)
  · have hbox := exists_multPrimalFamily_of_multDiophantineApproximationBound hm hn
      (multDiophantineApproximationBound_div hm hn Θ)
    exact (ENNReal.ofReal_le_ofReal hlt.le).trans
      (le_iSup_of_le ((m : ℝ) / n) (le_iSup_of_le ⟨le_rfl, hbox⟩ le_rfl))

/-- Parallelepiped-lattice characterization of the transposed multiplicative Diophantine exponent
$\omega_\times(\Theta^\intercal)$ using the dual family $\mathcal{G}(s, \delta)$ and dual lattice
points with nonzero `Fin n` block. -/
theorem multDiophantineExponent_transpose_eq_iSup_multDualFamily {n m : ℕ}
    (hm : 0 < m) (hn : 0 < n) (Θ : Matrix (Fin n) (Fin m) ℝ) :
    multDiophantineExponent Θᵀ =
      ⨆ (δ : ℝ) (_ : (n : ℝ) / m ≤ δ ∧
        ∀ s₀ : ℝ, ∃ s > s₀, ∃ P ∈ multDualFamily (m := m) (n := n) s δ,
          ∃ w ∈ P ∩ dualLattice Θ, ∃ i : Fin n, w (Sum.inr i) ≠ 0),
        ENNReal.ofReal δ := by
  refine le_antisymm ?_ (iSup₂_le fun δ ⟨_, hbox⟩ ↦
    le_multDiophantineExponent (multDiophantineApproximationBound_of_multDualFamily hbox))
  refine multDiophantineExponent_le_iff.2 fun δ hδ ↦ ?_
  rcases le_or_gt ((n : ℝ) / m) δ with hge | hlt
  · exact le_iSup_of_le δ (le_iSup_of_le
      ⟨hge, exists_multDualFamily_of_multDiophantineApproximationBound hm hn hδ⟩ le_rfl)
  · have hbox := exists_multDualFamily_of_multDiophantineApproximationBound hm hn
      (multDiophantineApproximationBound_div hn hm Θᵀ)
    exact (ENNReal.ofReal_le_ofReal hlt.le).trans
      (le_iSup_of_le ((n : ℝ) / m) (le_iSup_of_le ⟨le_rfl, hbox⟩ le_rfl))

/-! ### 3. Counterexamples for Unrestricted Parallelepiped Suprema and the Zero Vector -/

/-- Counterexample at the zero vector to the unrestricted upper bound $\Pi'(z) \le \|z\|_\infty$
on $\mathbb{Z}^k$: for every $k > 0$, $\Pi'(0) = 1 > 0 = \|0\|_\infty$. -/
theorem not_vecPiPrime_le_norm_int_zero {k : ℕ} (hk : 0 < k) :
    ¬ vecPiPrime (fun _ : Fin k ↦ ((0 : ℤ) : ℝ)) ≤ ‖(0 : Fin k → ℤ)‖ := by
  have hpow : vecPiPrime (fun _ : Fin k ↦ ((0 : ℤ) : ℝ)) ^ k = 1 := by
    rw [vecPiPrime_pow_natCast hk]; simp
  intro hle; rw [norm_zero] at hle
  have h0 : vecPiPrime (fun _ : Fin k ↦ ((0 : ℤ) : ℝ)) = 0 :=
    le_antisymm hle (zero_le_one.trans (one_le_vecPiPrime _))
  rw [h0, zero_pow hk.ne'] at hpow; norm_num at hpow

/-- The $2 \times 1$ real matrix $(\sqrt{2}, \sqrt{2})^\intercal$, having multiplicative
Diophantine exponent $1$ while its transpose $(\sqrt{2}, \sqrt{2})$ has multiplicative Diophantine
exponent $\top$. -/
noncomputable def dupSqrtTwoCol : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ Real.sqrt 2

/-- Entrywise evaluation of `dupSqrtTwoCol`. -/
@[simp, grind =]
theorem dupSqrtTwoCol_apply (i : Fin 2) (j : Fin 1) :
    dupSqrtTwoCol i j = Real.sqrt 2 :=
  (rfl)

/-- The multiplicative Diophantine exponent of `dupSqrtTwoCol` is `1`. -/
theorem multDiophantineExponent_dupSqrtTwoCol : multDiophantineExponent dupSqrtTwoCol = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [← diophantineExponent_sqrtTwoZero]
    refine multDiophantineExponent_le_iff.2 fun γ hγ ↦ le_diophantineExponent ?_
    rw [multDiophantineApproximationBound_def] at hγ
    rw [diophantineApproximationBound_def]; intro t₀
    obtain ⟨t, ht₀, x, y, hx, hxt, hyt⟩ := hγ t₀
    have hpow_nonneg : 0 ≤ t ^ (-γ) :=
      Real.rpow_nonneg (zero_le_one.trans ((one_le_vecPiPrime _).trans hxt)) _
    have hmin : min |Real.sqrt 2 * x 0 - y 0| |Real.sqrt 2 * x 0 - y 1| ≤ t ^ (-γ) := by
      have hmn_nn : 0 ≤ min |Real.sqrt 2 * x 0 - y 0| |Real.sqrt 2 * x 0 - y 1| :=
        le_min (abs_nonneg _) (abs_nonneg _)
      calc min |Real.sqrt 2 * x 0 - y 0| |Real.sqrt 2 * x 0 - y 1|
          = vecPi (fun _ : Fin 2 ↦ min |Real.sqrt 2 * x 0 - y 0| |Real.sqrt 2 * x 0 - y 1|) := by
            rw [vecPi_const (by decide : 0 < 2), abs_of_nonneg hmn_nn]
        _ ≤ vecPi (fun i : Fin 2 ↦ ∑ j, dupSqrtTwoCol i j * x j - y i) := vecPi_mono fun i ↦ by
            rw [abs_of_nonneg hmn_nn]; fin_cases i <;>
              [exact (min_le_left _ _).trans_eq (by simp);
               exact (min_le_right _ _).trans_eq (by simp)]
        _ ≤ t ^ (-γ) := hyt
    let y' : ℤ := if |Real.sqrt 2 * x 0 - y 0| ≤ |Real.sqrt 2 * x 0 - y 1| then y 0 else y 1
    refine ⟨t, ht₀, x, ![y', 0], hx, fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j; exact (le_max_right 1 _).trans (by simpa [vecPiPrime_fin_one] using hxt)
    · fin_cases i
      · rw [Fin.sum_univ_one]; simp only [Fin.isValue, sqrtTwoZero_apply, y']
        split_ifs with hle
        · exact min_eq_left hle ▸ hmin
        · exact min_eq_right (le_of_not_ge hle) ▸ hmin
      · simp [hpow_nonneg]
  · rw [← ENNReal.ofReal_one]
    refine le_multDiophantineExponent (multDiophantineApproximationBound_def _ _ |>.2 fun t₀ ↦ ?_)
    set t : ℝ := max t₀ 1 + 1
    have ht₁ : 1 < t := by simp only [t]; linarith [le_max_right t₀ 1]
    have htpos : 0 < t := zero_lt_one.trans ht₁
    obtain ⟨x, y₀, hx, hxt, hyt⟩ :=
      (Matrix.of fun (_ _ : Fin 1) ↦ Real.sqrt 2).dirichlet_linearForms ht₁
    refine ⟨t, by simp only [t]; linarith [le_max_left t₀ 1], x, fun _ ↦ y₀ 0, hx,
      by rw [vecPiPrime_fin_one]; exact max_le ht₁.le (hxt 0), ?_⟩
    have hpow_pos : 0 < t ^ (-1 : ℝ) := Real.rpow_pos_of_pos htpos _
    calc vecPi (fun i : Fin 2 ↦ ∑ j, dupSqrtTwoCol i j * x j - (y₀ 0 : ℝ))
        ≤ vecPi (fun _ : Fin 2 ↦ t ^ (-1 : ℝ)) := vecPi_mono fun i ↦ by
          rw [abs_of_pos hpow_pos]; simpa [Real.rpow_neg_one] using hyt 0
      _ = t ^ (-1 : ℝ) := by rw [vecPi_const (by decide : 0 < 2), abs_of_pos hpow_pos]

/-- The multiplicative Diophantine exponent of the $1 \times 2$ matrix `dupSqrtTwoColᵀ` is `⊤`. -/
theorem multDiophantineExponent_transpose_dupSqrtTwoCol :
    multDiophantineExponent dupSqrtTwoColᵀ = ⊤ := by
  refine top_unique (ENNReal.iSup_natCast ▸ iSup_le fun k ↦ ?_)
  rw [← ENNReal.ofReal_natCast]
  refine le_multDiophantineExponent (multDiophantineApproximationBound_def _ _ |>.2 fun t₀ ↦ ?_)
  set t : ℝ := max t₀ 1 + 1
  have ht₁ : 1 ≤ t := by simp only [t]; linarith [le_max_right t₀ 1]
  refine ⟨t, by simp only [t]; linarith [le_max_left t₀ 1], ![1, -1], ![0],
    fun h ↦ by simpa using congrFun h 0, ?_, ?_⟩
  · rwa [show vecPiPrime (fun j : Fin 2 ↦ ((![1, -1] : Fin 2 → ℤ) j : ℝ)) = 1 by
      rw [vecPiPrime_def, Fin.prod_univ_two]; norm_num]
  · rw [show vecPi (fun i : Fin 1 ↦ ∑ j : Fin 2, dupSqrtTwoColᵀ i j *
      ((![1, -1] : Fin 2 → ℤ) j : ℝ) - ((![0] : Fin 1 → ℤ) i : ℝ)) = 0 by
      rw [vecPi_fin_one, Fin.sum_univ_two]; simp]
    exact Real.rpow_nonneg (zero_le_one.trans ht₁) _

/-- Counterexample on the $2 \times 1$ matrix `dupSqrtTwoCol` ($m = 1, n = 2$, $m + n = 3 \ge 3$)
showing that the unrestricted primal parallelepiped supremum over $z \neq 0$ equals $\top$, while
$\omega_\times(\Theta) = 1$. -/
theorem omega_mult_primal_unrestricted_counterexample :
    3 ≤ 1 + 2 ∧ multDiophantineExponent dupSqrtTwoCol = 1 ∧
      (⨆ (γ : ℝ) (_ : ((1 : ℕ) : ℝ) / (2 : ℕ) ≤ γ ∧
        ∀ t₀ : ℝ, ∃ t > t₀, ∃ P ∈ multPrimalFamily (m := 1) (n := 2) t γ,
          ∃ z ∈ P ∩ primalLattice dupSqrtTwoCol, z ≠ 0), ENNReal.ofReal γ) = ⊤ ∧
      multDiophantineExponent dupSqrtTwoCol ≠
        ⨆ (γ : ℝ) (_ : ((1 : ℕ) : ℝ) / (2 : ℕ) ≤ γ ∧
          ∀ t₀ : ℝ, ∃ t > t₀, ∃ P ∈ multPrimalFamily (m := 1) (n := 2) t γ,
            ∃ z ∈ P ∩ primalLattice dupSqrtTwoCol, z ≠ 0), ENNReal.ofReal γ := by
  have htop : (⨆ (γ : ℝ) (_ : ((1 : ℕ) : ℝ) / (2 : ℕ) ≤ γ ∧
      ∀ t₀ : ℝ, ∃ t > t₀, ∃ P ∈ multPrimalFamily (m := 1) (n := 2) t γ,
        ∃ z ∈ P ∩ primalLattice dupSqrtTwoCol, z ≠ 0), ENNReal.ofReal γ) = ⊤ := by
    refine top_unique (ENNReal.iSup_natCast ▸ iSup_le fun k ↦ ?_)
    have hk_le : (k : ℝ≥0∞) ≤ ENNReal.ofReal ((k : ℝ) + 1) :=
      ENNReal.ofReal_natCast k ▸ ENNReal.ofReal_le_ofReal (by linarith)
    refine hk_le.trans (le_iSup_of_le ((k : ℝ) + 1) (le_iSup_of_le
      ⟨by have := Nat.cast_nonneg (α := ℝ) k; norm_num; linarith, fun t₀ ↦ ?_⟩ le_rfl))
    set t : ℝ := max t₀ 1 + 1
    have ht₁ : 1 ≤ t := by simp only [t]; linarith [le_max_right t₀ 1]
    have htpos : 0 < t := zero_lt_one.trans_le ht₁
    let lam : Fin 1 → ℝ := ![t]; let mu : Fin 2 → ℝ := ![1, t ^ (-2 * ((k : ℝ) + 1))]
    let z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) := WithLp.toLp 2 (Sum.elim ![0] ![1, 0])
    refine ⟨t, by simp only [t]; linarith [le_max_left t₀ 1], multBox lam mu, ?_, z, ⟨?_, ?_⟩,
      fun h0 ↦ by simpa [z] using congrArg (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 2) ↦
        v (Sum.inr 0)) h0⟩
    · refine mem_multPrimalFamily.2 ⟨lam, mu, fun j ↦ by fin_cases j; exact htpos, fun i ↦ by
        fin_cases i <;> [exact zero_lt_one; exact Real.rpow_pos_of_pos htpos _],
        by rw [vecPi_fin_one]; exact abs_of_pos htpos, ?_, fun j ↦ by fin_cases j; exact ht₁, rfl⟩
      rw [vecPi_eq_prod_rpow, Fin.prod_univ_two]
      simp only [mu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        abs_one, one_mul, abs_of_pos (Real.rpow_pos_of_pos htpos _), ← Real.rpow_mul htpos.le]
      congr 1; ring
    · refine mem_multBox.2 ⟨fun j ↦ by fin_cases j; simpa [z, lam] using htpos.le, fun i ↦ ?_⟩
      fin_cases i
      · simp [z, mu]
      · simpa [z, mu] using (Real.rpow_pos_of_pos htpos (-2 * ((k : ℝ) + 1))).le
    · exact mem_primalLattice_iff.2
        ⟨![0], ![1, 0], fun j ↦ by fin_cases j; simp [z], fun i ↦ by fin_cases i <;> simp [z]⟩
  exact ⟨by decide, multDiophantineExponent_dupSqrtTwoCol, htop, by
    rw [multDiophantineExponent_dupSqrtTwoCol, htop]; exact ENNReal.one_ne_top⟩

/-- Counterexample on the $1 \times 2$ matrix `dupSqrtTwoColᵀ` ($m = 2, n = 1$, $m + n = 3 \ge 3$)
showing that the unrestricted dual parallelepiped supremum over $w \neq 0$ equals $\top$, while
$\omega_\times((\Theta^\intercal)^\intercal) = 1$. -/
theorem omega_mult_dual_unrestricted_counterexample :
    3 ≤ 2 + 1 ∧ multDiophantineExponent (dupSqrtTwoColᵀ : Matrix (Fin 1) (Fin 2) ℝ)ᵀ = 1 ∧
      (⨆ (δ : ℝ) (_ : ((1 : ℕ) : ℝ) / (2 : ℕ) ≤ δ ∧
        ∀ s₀ : ℝ, ∃ s > s₀, ∃ P ∈ multDualFamily (m := 2) (n := 1) s δ,
          ∃ w ∈ P ∩ dualLattice (dupSqrtTwoColᵀ : Matrix (Fin 1) (Fin 2) ℝ), w ≠ 0),
        ENNReal.ofReal δ) = ⊤ ∧
      multDiophantineExponent (dupSqrtTwoColᵀ : Matrix (Fin 1) (Fin 2) ℝ)ᵀ ≠
        ⨆ (δ : ℝ) (_ : ((1 : ℕ) : ℝ) / (2 : ℕ) ≤ δ ∧
          ∀ s₀ : ℝ, ∃ s > s₀, ∃ P ∈ multDualFamily (m := 2) (n := 1) s δ,
            ∃ w ∈ P ∩ dualLattice (dupSqrtTwoColᵀ : Matrix (Fin 1) (Fin 2) ℝ), w ≠ 0),
          ENNReal.ofReal δ := by
  have hbase : multDiophantineExponent (dupSqrtTwoColᵀ : Matrix (Fin 1) (Fin 2) ℝ)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact multDiophantineExponent_dupSqrtTwoCol
  have htop : (⨆ (δ : ℝ) (_ : ((1 : ℕ) : ℝ) / (2 : ℕ) ≤ δ ∧
      ∀ s₀ : ℝ, ∃ s > s₀, ∃ P ∈ multDualFamily (m := 2) (n := 1) s δ,
        ∃ w ∈ P ∩ dualLattice (dupSqrtTwoColᵀ : Matrix (Fin 1) (Fin 2) ℝ), w ≠ 0),
      ENNReal.ofReal δ) = ⊤ := by
    refine top_unique (ENNReal.iSup_natCast ▸ iSup_le fun k ↦ ?_)
    have hk_le : (k : ℝ≥0∞) ≤ ENNReal.ofReal ((k : ℝ) + 1) :=
      ENNReal.ofReal_natCast k ▸ ENNReal.ofReal_le_ofReal (by linarith)
    refine hk_le.trans (le_iSup_of_le ((k : ℝ) + 1) (le_iSup_of_le
      ⟨by have := Nat.cast_nonneg (α := ℝ) k; norm_num; linarith, fun s₀ ↦ ?_⟩ le_rfl))
    set s : ℝ := max s₀ 1 + 1
    have hs₁ : 1 ≤ s := by simp only [s]; linarith [le_max_right s₀ 1]
    have hspos : 0 < s := zero_lt_one.trans_le hs₁
    let lam : Fin 2 → ℝ := ![1, s ^ (-2 * ((k : ℝ) + 1))]; let mu : Fin 1 → ℝ := ![s]
    let w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![1, 0] ![0])
    refine ⟨s, by simp only [s]; linarith [le_max_left s₀ 1], multBox lam mu, ?_, w, ⟨?_, ?_⟩,
      fun h0 ↦ by simpa [w] using congrArg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦
        v (Sum.inl 0)) h0⟩
    · refine mem_multDualFamily.2 ⟨lam, mu, fun j ↦ by
        fin_cases j <;> [exact zero_lt_one; exact Real.rpow_pos_of_pos hspos _],
        fun i ↦ by fin_cases i; exact hspos, ?_,
        by rw [vecPi_fin_one]; exact abs_of_pos hspos, fun i ↦ by fin_cases i; exact hs₁, rfl⟩
      rw [vecPi_eq_prod_rpow, Fin.prod_univ_two]
      simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        abs_one, one_mul, abs_of_pos (Real.rpow_pos_of_pos hspos _), ← Real.rpow_mul hspos.le]
      congr 1; ring
    · refine mem_multBox.2 ⟨fun j ↦ ?_, fun i ↦ by fin_cases i; simpa [w, mu] using hspos.le⟩
      fin_cases j
      · simp [w, lam]
      · simpa [w, lam] using (Real.rpow_pos_of_pos hspos (-2 * ((k : ℝ) + 1))).le
    · exact mem_dualLattice_iff.2
        ⟨![1, 0], ![0], fun j ↦ by fin_cases j <;> simp [w], fun i ↦ by fin_cases i; simp [w]⟩
  exact ⟨by decide, hbase, htop, by rw [hbase, htop]; exact ENNReal.one_ne_top⟩

/-! ### 4. Pseudocompound Weight Inversion and Multiplicative Transference -/

private lemma exists_pseudocompound_eq {m n : ℕ} (hmn : 3 ≤ m + n)
    {lamS : Fin m → ℝ} {muS : Fin n → ℝ} (hlamS : ∀ j, 0 < lamS j) (hmuS : ∀ i, 0 < muS i) :
    ∃ (lam : Fin m → ℝ) (mu : Fin n → ℝ), (∀ j, 0 < lam j) ∧ (∀ i, 0 < mu i) ∧
      pseudocompoundLeft lam mu = lamS ∧ pseudocompoundRight lam mu = muS := by
  have hD_pos : (0 : ℝ) < (m : ℝ) + n - 1 := by
    have : (3 : ℝ) ≤ m + n := by exact_mod_cast hmn
    linarith
  set Q : ℝ := (∏ j : Fin m, lamS j) * (∏ i : Fin n, muS i)
  have hQ_pos : 0 < Q :=
    mul_pos (Finset.prod_pos fun j _ ↦ hlamS j) (Finset.prod_pos fun i _ ↦ hmuS i)
  set P : ℝ := Q ^ ((1 : ℝ) / ((m : ℝ) + n - 1))
  have hP_pos : 0 < P := Real.rpow_pos_of_pos hQ_pos _
  let lam : Fin m → ℝ := fun j ↦ (lamS j)⁻¹ * P; let mu : Fin n → ℝ := fun i ↦ (muS i)⁻¹ * P
  have hprod_eq : (∏ j : Fin m, lam j) * (∏ i : Fin n, mu i) = P := by
    have hL : ∏ j : Fin m, lam j = (∏ j : Fin m, lamS j)⁻¹ * P ^ m := by
      simp [lam, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hM : ∏ i : Fin n, mu i = (∏ i : Fin n, muS i)⁻¹ * P ^ n := by
      simp [mu, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hQ_eq : Q = P ^ ((m : ℝ) + n - 1) := by
      rw [← Real.rpow_mul hQ_pos.le, one_div_mul_cancel hD_pos.ne', Real.rpow_one]
    rw [hL, hM]
    calc (∏ j : Fin m, lamS j)⁻¹ * P ^ m * ((∏ i : Fin n, muS i)⁻¹ * P ^ n)
        = Q⁻¹ * (P ^ m * P ^ n) := by simp only [Q, mul_inv_rev]; ring
      _ = P ^ (-((m : ℝ) + n - 1)) * P ^ ((m : ℝ) + n) := by
          rw [hQ_eq, ← Real.rpow_neg hP_pos.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_add hP_pos]
      _ = P := by rw [← Real.rpow_add hP_pos, show -((m : ℝ) + n - 1) + ((m : ℝ) + n) = 1 by ring,
          Real.rpow_one]
  refine ⟨lam, mu, fun j ↦ mul_pos (inv_pos.2 (hlamS j)) hP_pos,
    fun i ↦ mul_pos (inv_pos.2 (hmuS i)) hP_pos,
    funext fun j ↦ by
      rw [pseudocompoundLeft_apply, mul_assoc, hprod_eq]; simp only [lam, mul_inv_rev, inv_inv]
      field_simp [hP_pos.ne'],
    funext fun i ↦ by
      rw [pseudocompoundRight_apply, mul_assoc, hprod_eq]; simp only [mu, mul_inv_rev, inv_inv]
      field_simp [hP_pos.ne']⟩

/-- **Pseudocompound weight inversion**: for $m, n \ge 1$ with $m + n \ge 3$, $s > 0$,
$\delta \ge 0$, and strictly positive weights $\lambda \in \mathbb{R}^m$, $\mu \in \mathbb{R}^n$,
if $\mathcal{P}(\lambda^\ast, \mu^\ast) \in \mathcal{G}(s, \delta)$, then for
$t = s^{((n - 1)\delta + n) / (m + n - 1)}$ and $\gamma = (m\delta + m - 1) / ((n - 1)\delta + n)$
one has $\Pi(\lambda) = t$, $\Pi(\mu) = t^{-\gamma}$, and
$\mu_i \le s^{(n - m\delta) / (m + n - 1)}$ for every $i$. -/
theorem pseudocompound_mem_multDualFamily_props {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 3 ≤ m + n) {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ)
    {lam : Fin m → ℝ} {mu : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) (hmu : ∀ i, 0 < mu i)
    (hmem : multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu) ∈
      multDualFamily s δ) :
    let t := s ^ ((((n : ℝ) - 1) * δ + n) / ((m : ℝ) + n - 1))
    let γ := ((m : ℝ) * δ + m - 1) / (((n : ℝ) - 1) * δ + n)
    vecPi lam = t ∧ vecPi mu = t ^ (-γ) ∧
      ∀ i : Fin n, mu i ≤ s ^ (((n : ℝ) - m * δ) / ((m : ℝ) + n - 1)) := by
  intro t γ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn1 : (3 : ℝ) ≤ m + n := by exact_mod_cast hmn
  have hD_pos : (0 : ℝ) < (m : ℝ) + n - 1 := by linarith
  have hA_pos : (0 : ℝ) < ((n : ℝ) - 1) * δ + n := by nlinarith [mul_nonneg (sub_nonneg.2 hn1) hδ]
  obtain ⟨lamS, muS, hlamS, hmuS, hpi_lamS, hpi_muS, honeS, heq⟩ := mem_multDualFamily.1 hmem
  obtain ⟨hlam_eq, hmu_eq⟩ := multBox_inj (fun j ↦ (pseudocompoundLeft_pos hlam hmu j).le)
    (fun i ↦ (pseudocompoundRight_pos hlam hmu i).le)
    (fun j ↦ (hlamS j).le) (fun i ↦ (hmuS i).le) heq
  rw [← hlam_eq] at hpi_lamS; rw [← hmu_eq] at hpi_muS honeS
  set L : ℝ := ∏ j : Fin m, lam j; set M : ℝ := ∏ i : Fin n, mu i; set P : ℝ := L * M
  have hL_pos : 0 < L := Finset.prod_pos fun j _ ↦ hlam j
  have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ hmu i
  have hP_pos : 0 < P := mul_pos hL_pos hM_pos
  have hL_eq : L⁻¹ * P ^ m = s ^ (-(m : ℝ) * δ) := by
    have h1 : ∏ j : Fin m, pseudocompoundLeft lam mu j =
        (vecPi (pseudocompoundLeft lam mu)) ^ m := by
      rw [vecPi_pow_natCast hm]
      exact Finset.prod_congr rfl fun j _ ↦ (abs_of_pos (pseudocompoundLeft_pos hlam hmu j)).symm
    have h2 : ∏ j : Fin m, pseudocompoundLeft lam mu j = L⁻¹ * P ^ m := by
      simp only [pseudocompoundLeft_apply, mul_assoc, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← mul_pow, L, M, P]
    rw [← h2, h1, hpi_lamS, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; congr 1; ring
  have hM_eq : M⁻¹ * P ^ n = s ^ (n : ℝ) := by
    have h1 : ∏ i : Fin n, pseudocompoundRight lam mu i =
        (vecPi (pseudocompoundRight lam mu)) ^ n := by
      rw [vecPi_pow_natCast hn]
      exact Finset.prod_congr rfl fun i _ ↦ (abs_of_pos (pseudocompoundRight_pos hlam hmu i)).symm
    have h2 : ∏ i : Fin n, pseudocompoundRight lam mu i = M⁻¹ * P ^ n := by
      simp only [pseudocompoundRight_apply, mul_assoc, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← mul_pow, L, M, P]
    rw [← h2, h1, hpi_muS, Real.rpow_natCast]
  have hP_pow : P ^ ((m : ℝ) + n - 1) = s ^ ((n : ℝ) - m * δ) := by
    have hmul := congrArg₂ (· * ·) hL_eq hM_eq
    have hlhs : L⁻¹ * P ^ m * (M⁻¹ * P ^ n) = P ^ ((m : ℝ) + n - 1) := by
      calc L⁻¹ * P ^ m * (M⁻¹ * P ^ n) = P⁻¹ * (P ^ m * P ^ n) := by
            simp only [P, mul_inv_rev]; ring
        _ = P ^ (-1 : ℝ) * (P ^ (m : ℝ) * P ^ (n : ℝ)) := by
            rw [Real.rpow_neg_one, Real.rpow_natCast, Real.rpow_natCast]
        _ = P ^ ((m : ℝ) + n - 1) := by
            rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]; congr 1; ring
    rwa [hlhs, ← Real.rpow_add hs, show -(m : ℝ) * δ + n = (n : ℝ) - m * δ by ring] at hmul
  have hP_eq : P = s ^ (((n : ℝ) - m * δ) / ((m : ℝ) + n - 1)) := by
    calc P = (P ^ ((m : ℝ) + n - 1)) ^ ((1 : ℝ) / ((m : ℝ) + n - 1)) := by
          rw [← Real.rpow_mul hP_pos.le, mul_one_div_cancel hD_pos.ne', Real.rpow_one]
      _ = s ^ (((n : ℝ) - m * δ) / ((m : ℝ) + n - 1)) := by
          rw [hP_pow, ← Real.rpow_mul hs.le, mul_one_div]
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hs _
  have hL_val : L = t ^ (m : ℝ) := by
    have h1 : L = P ^ (m : ℝ) * s ^ ((m : ℝ) * δ) := by
      have hmul := congrArg (L * ·) hL_eq
      rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul] at hmul
      rw [Real.rpow_natCast, hmul, mul_assoc, ← Real.rpow_add hs,
        show -(m : ℝ) * δ + (m : ℝ) * δ = 0 by ring, Real.rpow_zero, mul_one]
    rw [h1, hP_eq, ← Real.rpow_mul hs.le, ← Real.rpow_add hs,
      show t ^ (m : ℝ) = s ^ (((((n : ℝ) - 1) * δ + n) / ((m : ℝ) + n - 1)) * m) by
        rw [← Real.rpow_mul hs.le]]
    congr 1; field_simp [hD_pos.ne']; ring
  have hM_val : M = (t ^ (-γ)) ^ (n : ℝ) := by
    have h1 : M = P ^ (n : ℝ) * s ^ (-(n : ℝ)) := by
      have hmul := congrArg (M * ·) hM_eq
      rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at hmul
      rw [Real.rpow_natCast, hmul, mul_assoc, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero,
        mul_one]
    rw [h1, hP_eq, ← Real.rpow_mul hs.le, ← Real.rpow_add hs, ← Real.rpow_mul ht_pos.le,
      show t ^ (-γ * n) = s ^ (((((n : ℝ) - 1) * δ + n) / ((m : ℝ) + n - 1)) * (-γ * n)) by
        rw [← Real.rpow_mul hs.le]]
    congr 1; dsimp only [γ]; field_simp [hA_pos.ne', hD_pos.ne']; ring
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [vecPi_eq_prod_rpow,
      show ∏ j : Fin m, |lam j| = L from Finset.prod_congr rfl fun j _ ↦ abs_of_pos (hlam j),
      hL_val, ← Real.rpow_mul ht_pos.le, mul_one_div_cancel (Nat.cast_ne_zero.2 hm.ne'),
      Real.rpow_one]
  · rw [vecPi_eq_prod_rpow,
      show ∏ i : Fin n, |mu i| = M from Finset.prod_congr rfl fun i _ ↦ abs_of_pos (hmu i),
      hM_val, ← Real.rpow_mul (Real.rpow_pos_of_pos ht_pos (-γ)).le,
      mul_one_div_cancel (Nat.cast_ne_zero.2 hn.ne'), Real.rpow_one]
  · have hmul := mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using honeS i) (hmu i).le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ (hmu i).ne', one_mul] at hmul
    exact hmul.trans_eq (by simpa [P, L, M] using hP_eq)

/-- **German's multiplicative transference theorem (dual-to-primal form)**: for every $n \times m$
real matrix $\Theta$ with $m, n \ge 1$ and $m + n \ge 3$,
$$\frac{m\,\omega_\times(\Theta^\intercal) + m - 1}{(n - 1)\,\omega_\times(\Theta^\intercal) + n}
  \le \omega_\times(\Theta).$$ -/
theorem mult_dyson_transference_transpose_le {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 3 ≤ m + n) (Θ : Matrix (Fin n) (Fin m) ℝ) :
    dysonTransferenceMap n m (multDiophantineExponent Θᵀ) ≤ multDiophantineExponent Θ := by
  have hmin : (m : ℝ≥0∞) / n ≤ multDiophantineExponent Θ :=
    (div_le_diophantineExponent hm hn Θ).trans
      (diophantineExponent_le_multDiophantineExponent hm hn Θ)
  refine dysonTransferenceMap_le_of_forall_lt hn hm hmin fun δ hδ_min hδ_lt ↦ ?_
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmn1 : (3 : ℝ) ≤ m + n := by exact_mod_cast hmn
  rcases eq_or_lt_of_le hδ_min with rfl | hδ_gt
  · have hD_ne : (m : ℝ) + n - 1 ≠ 0 := by linarith
    have heq : ((m : ℝ) * ((n : ℝ) / m) + m - 1) / (((n : ℝ) - 1) * ((n : ℝ) / m) + n) =
        (m : ℝ) / n := by
      rw [show (m : ℝ) * ((n : ℝ) / m) + m - 1 = (m : ℝ) + n - 1 by field_simp [hm_pos.ne']; ring,
        show ((n : ℝ) - 1) * ((n : ℝ) / m) + n = n * ((m : ℝ) + n - 1) / m by
          field_simp [hm_pos.ne']; ring]
      field_simp [hn_pos.ne', hD_ne]
    rw [heq, ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    exact hmin
  · have hA_pos : 0 < ((n : ℝ) - 1) * δ + n := by
      nlinarith [mul_nonneg (sub_nonneg.2 hn1) ((div_pos hn_pos hm_pos).trans hδ_gt).le]
    have hD_pos : 0 < (m : ℝ) + n - 1 := by linarith
    have hmd_gt : (n : ℝ) < m * δ := by linarith [(div_lt_iff₀ hm_pos).1 hδ_gt]
    set γ : ℝ := ((m : ℝ) * δ + m - 1) / (((n : ℝ) - 1) * δ + n)
    set α : ℝ := (((n : ℝ) - 1) * δ + n) / ((m : ℝ) + n - 1)
    set β : ℝ := ((m : ℝ) * δ - n) / ((m : ℝ) + n - 1)
    have hα_pos : 0 < α := div_pos hA_pos hD_pos
    have hβ_pos : 0 < β := div_pos (sub_pos.2 hmd_gt) hD_pos
    set c₁ : ℝ := Real.sqrt ((n : ℝ) + 1) ^ ((1 : ℝ) / (n : ℝ))
    have hc₁_gt : 1 < c₁ := Real.one_lt_rpow
      (by simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : (1 : ℝ) < (n : ℝ) + 1))
      (one_div_pos.2 hn_pos)
    have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁_gt
    have hG_exists := exists_multDualFamily_of_multDiophantineApproximationBound hm hn
      (exists_multDiophantineApprox_of_lt hδ_lt)
    refine ofReal_le_multDiophantineExponent_of_forall_lt fun γ' hγ' ↦ ?_
    rw [multDiophantineApproximationBound_def]; intro t₀
    set ε : ℝ := γ - γ'; have hε_pos : 0 < ε := sub_pos.2 hγ'
    set T₀ : ℝ := max (max t₀ 1) (c₁ ^ ((1 + γ) / ε))
    have hT₀_ge1 : 1 ≤ T₀ := (le_max_right t₀ 1).trans (le_max_left _ _)
    have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀_ge1
    obtain ⟨s, hs, P, hP, w, ⟨hw_box, hw_lat⟩, ⟨i₀, hi₀⟩⟩ :=
      hG_exists (max (max 1 (T₀ ^ (1 / α))) (c₁ ^ (1 / β)))
    have hs_pos : 0 < s :=
      zero_lt_one.trans (((le_max_left 1 _).trans (le_max_left _ _)).trans_lt hs)
    set t : ℝ := s ^ α
    have ht_gt_T₀ : T₀ < t := by
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hT₀_pos.le _)
        (((le_max_right 1 _).trans (le_max_left _ _)).trans_lt hs) hα_pos
      rwa [← Real.rpow_mul hT₀_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one] at hpow
    have ht_gt1 : 1 < t := hT₀_ge1.trans_lt ht_gt_T₀
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt1
    have hc₁_s_lt1 : c₁ * s ^ (((n : ℝ) - m * δ) / ((m : ℝ) + n - 1)) < 1 := by
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hc₁_pos.le _)
        ((le_max_right _ _).trans_lt hs) hβ_pos
      rw [← Real.rpow_mul hc₁_pos.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at hpow
      rw [show ((n : ℝ) - m * δ) / ((m : ℝ) + n - 1) = -β by dsimp only [β]; ring,
        Real.rpow_neg hs_pos.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hs_pos β)]
      exact hpow
    obtain ⟨lamS, muS, hlamS, hmuS, hpi_lamS, hpi_muS, honeS, rfl⟩ := mem_multDualFamily.1 hP
    obtain ⟨lam, mu, hlam, hmu, hlam_eq, hmu_eq⟩ := exists_pseudocompound_eq hmn hlamS hmuS
    have hP_pseudo : multBox (pseudocompoundLeft lam mu) (pseudocompoundRight lam mu) ∈
        multDualFamily s δ := by
      rw [hlam_eq, hmu_eq]
      exact mem_multDualFamily.2 ⟨lamS, muS, hlamS, hmuS, hpi_lamS, hpi_muS, honeS, rfl⟩
    obtain ⟨hpi_lam, hpi_mu, hmu_le⟩ := pseudocompound_mem_multDualFamily_props hm hn hmn hs_pos
      ((div_pos hn_pos hm_pos).trans hδ_gt).le hlam hmu hP_pseudo
    obtain ⟨hhat_one, _, hhat_pi, z, ⟨hz_box, hz_lat⟩, hz0⟩ :=
      mult_mahler_transference hm hn Θ hlam hmu (hpi_lam.symm ▸ ht_gt1.le)
        (by rw [hlam_eq, hmu_eq]; exact ⟨w, ⟨hw_box, hw_lat⟩, ⟨i₀, hi₀⟩⟩)
    rw [smul_multBox _ _ hc₁_pos, mem_multBox] at hz_box
    rw [SetLike.mem_coe, mem_primalLattice_iff] at hz_lat
    obtain ⟨x, y, hzx, hzy⟩ := hz_lat
    have hx0 : x ≠ 0 := fun hx_zero ↦ by
      have hy0 : y = 0 := funext fun i ↦ by
        have hzi := hzy i
        simp only [hx_zero, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
          sub_zero] at hzi
        have hyi : |(y i : ℝ)| < 1 := calc |(y i : ℝ)| = |z (Sum.inr i)| := by rw [hzi]
          _ ≤ c₁ * mu i := hz_box.2 i
          _ ≤ c₁ * s ^ (((n : ℝ) - m * δ) / ((m : ℝ) + n - 1)) :=
              mul_le_mul_of_nonneg_left (hmu_le i) hc₁_pos.le
          _ < 1 := hc₁_s_lt1
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast hyi)
      exact hz0 <| by ext (j | i) <;> simp [hzx, hzy, hx_zero, hy0]
    set t' : ℝ := c₁ * t
    have ht'_gt_T₀ : T₀ < t' := ht_gt_T₀.trans (lt_mul_of_one_lt_left ht_pos hc₁_gt)
    have ht'_pos : 0 < t' := mul_pos hc₁_pos ht_pos
    refine ⟨t', ((le_max_left t₀ 1).trans (le_max_left _ _)).trans_lt ht'_gt_T₀, x, y, hx0, ?_, ?_⟩
    · have hge1 : ∀ j, 1 ≤ |c₁ * lambdaHat lam j| := fun j ↦ by
        have h1 : 1 ≤ c₁ * lambdaHat lam j :=
          (hhat_one j).trans (le_mul_of_one_le_left (zero_le_one.trans (hhat_one j)) hc₁_gt.le)
        rwa [abs_of_nonneg (zero_le_one.trans h1)]
      calc vecPiPrime (fun j ↦ (x j : ℝ))
          ≤ vecPiPrime (fun j ↦ c₁ * lambdaHat lam j) := vecPiPrime_mono fun j ↦ by
            rw [← hzx j, abs_of_pos (mul_pos hc₁_pos (zero_lt_one.trans_le (hhat_one j)))]
            exact hz_box.1 j
        _ = vecPi (fun j ↦ c₁ * lambdaHat lam j) := vecPiPrime_eq_vecPi_of_one_le hge1
        _ = c₁ * vecPi (lambdaHat lam) := vecPi_smul_of_nonneg hm hc₁_pos.le (lambdaHat lam)
        _ = t' := by rw [hhat_pi, hpi_lam]
    · have hcpow : c₁ ^ (1 + γ) ≤ t' ^ ε := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hc₁_pos.le _)
          ((le_max_right _ _).trans ht'_gt_T₀.le) hε_pos.le
        rwa [← Real.rpow_mul hc₁_pos.le, div_mul_cancel₀ _ hε_pos.ne'] at hpow
      calc vecPi (fun i ↦ ∑ j, Θ i j * x j - y i)
          ≤ vecPi (c₁ • mu) := vecPi_mono fun i ↦ by
            rw [Pi.smul_apply, smul_eq_mul, abs_sub_comm, ← hzy i,
              abs_of_pos (mul_pos hc₁_pos (hmu i))]
            exact hz_box.2 i
        _ = c₁ * t ^ (-γ) := by rw [vecPi_smul_of_nonneg hn hc₁_pos.le mu, hpi_mu]
        _ = c₁ ^ (1 + γ) * t' ^ (-γ) := by
            rw [show t = t' / c₁ by simp [t', ne_of_gt hc₁_pos],
              Real.div_rpow ht'_pos.le hc₁_pos.le, div_eq_mul_inv, ← Real.rpow_neg hc₁_pos.le,
              neg_neg, Real.rpow_add hc₁_pos, Real.rpow_one]; ring
        _ ≤ t' ^ ε * t' ^ (-γ) :=
            mul_le_mul_of_nonneg_right hcpow (Real.rpow_nonneg ht'_pos.le _)
        _ = t' ^ (-γ') := by rw [← Real.rpow_add ht'_pos]; congr 1; simp [ε]; ring

/-- **German's multiplicative transference theorem**: for every $n \times m$ real matrix $\Theta$
with $m, n \ge 1$ and $m + n \ge 3$,
$$\frac{n\,\omega_\times(\Theta) + n - 1}{(m - 1)\,\omega_\times(\Theta) + m} \le
  \omega_\times(\Theta^\intercal).$$ -/
theorem mult_dyson_transference {n m : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : 3 ≤ m + n)
    (Θ : Matrix (Fin n) (Fin m) ℝ) :
    dysonTransferenceMap m n (multDiophantineExponent Θ) ≤ multDiophantineExponent Θᵀ := by
  have h := mult_dyson_transference_transpose_le hn hm (by omega) Θᵀ
  rwa [Matrix.transpose_transpose] at h

/-! ### 5. Non-Vacuity and Sharpness Witness -/

/-- Non-vacuous witness for `mult_dyson_transference` on the $1 \times 2$ matrix
`dupSqrtTwoColᵀ = (√2, √2)` (attaining exact equality `1 = 1`) and its $2 \times 1$ transpose
`dupSqrtTwoCol` (exhibiting strict inequality `3 < ⊤`). -/
theorem mult_dyson_transference_witness :
    multDiophantineExponent (dupSqrtTwoColᵀ : Matrix (Fin 1) (Fin 2) ℝ) = ⊤ ∧
      multDiophantineExponent ((dupSqrtTwoColᵀ : Matrix (Fin 1) (Fin 2) ℝ)ᵀ) = 1 ∧
      dysonTransferenceMap 2 1
          (multDiophantineExponent (dupSqrtTwoColᵀ : Matrix (Fin 1) (Fin 2) ℝ)) =
        multDiophantineExponent ((dupSqrtTwoColᵀ : Matrix (Fin 1) (Fin 2) ℝ)ᵀ) ∧
      dysonTransferenceMap 2 1
          (multDiophantineExponent (dupSqrtTwoColᵀ : Matrix (Fin 1) (Fin 2) ℝ)) ≤
        multDiophantineExponent ((dupSqrtTwoColᵀ : Matrix (Fin 1) (Fin 2) ℝ)ᵀ) ∧
      dysonTransferenceMap 1 2 (multDiophantineExponent dupSqrtTwoCol) = 3 ∧
      dysonTransferenceMap 1 2 (multDiophantineExponent dupSqrtTwoCol) <
        multDiophantineExponent dupSqrtTwoColᵀ := by
  have h1 := mult_dyson_transference (by decide : 0 < 2) (by decide : 0 < 1)
    (by decide : 3 ≤ 2 + 1) (dupSqrtTwoColᵀ : Matrix (Fin 1) (Fin 2) ℝ)
  have h2 := dysonTransferenceMap_one_left (by decide : 0 < 2) (1 : ℝ≥0∞)
  have htop := multDiophantineExponent_transpose_dupSqrtTwoCol
  have hbase := multDiophantineExponent_dupSqrtTwoCol
  refine ⟨htop, by simpa using hbase, ?_, h1, ?_, ?_⟩
  · rw [htop, dysonTransferenceMap_top, Matrix.transpose_transpose, hbase]; norm_num
  · rw [hbase, h2]; norm_num
  · rw [hbase, h2, htop]; norm_num

end Papers.arxiv_2301_01646
