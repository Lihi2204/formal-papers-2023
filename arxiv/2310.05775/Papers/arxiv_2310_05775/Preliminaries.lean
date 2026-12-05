module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lisa Sauermann and Zixuan Xu, "Essential Covers of the Hypercube require many Hyperplanes",
arXiv:2310.05775, https://arxiv.org/abs/2310.05775 (DOI: 10.1017/s0963548324000257). Original
paper copyright (c) 2023-2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2310_05775/README.md. -/

public import PaperLib.Combinatorics.SignCube
public import PaperLib.Probability.Combinatorics.MagnitudeSpread

/-!
# Essential Covers, Skew Covers, and Preliminaries for `arXiv:2310.05775`

Formalization of Sections 1 and 2 (`intro.tex` and `prelim.tex`) of Lisa Sauermann and Zixuan Xu,
*Essential Covers of the Hypercube require many Hyperplanes* (`arXiv:2310.05775`), specializing the
general hyperplane-cover, Bang-inequality, base-10 magnitude, and concentration tools from
`PaperLib.Combinatorics.SignCube` and `PaperLib.Probability.Combinatorics.MagnitudeSpread`
to the finite-dimensional sign hypercube $\{\pm 1\}^n$.

## Main declarations

- `SignCube.HasAtLeastMagnitudes`, `SignCube.hasAtLeastMagnitudes_def`,
  `SignCube.hasAtLeastMagnitudes_iff`, `SignCube.hasAtLeastMagnitudes_iff_exists_subset`: predicate
  that a vector $v \in \mathbb{R}^n$ has at least $S$ nonzero coordinates of distinct base-10
  magnitudes, with subset-existence equivalence.
- `SignCube.skewCover_card_lower_bound`: $n / 2 \le k$ lower bound for any $k$-hyperplane skew
  cover of $\{\pm 1\}^n$ ($n > 0$).
- `SignCube.skewCover_sum_const_construction`: explicit $(n + 1)$-hyperplane skew cover
  $\sum_{j=0}^{n-1} x_j = n - 2t$ ($0 \le t \le n$) of $\{\pm 1\}^n$.
- `SignCube.essentialCover_rowSupport_card_le`: Linial–Radhakrishnan row-support bound
  $|\mathrm{supp}(v_i)| \le 2k$ for any essential cover of $\{\pm 1\}^n$ by $k$ hyperplanes.
- `ProbabilityTheory.manyMagnitudes_antiConcentration`: exponential anti-concentration bound
  $(2 / 3)^{\lceil S / 2 \rceil}$ for biased $\{\pm 1\}^n$ linear forms with at least $S$ distinct
  magnitudes.
- `Matrix.bang_lemma_signCube`: Bang's sign-vector lemma for real symmetric matrices with unit
  diagonal.
- `Matrix.bang_cor_linf_one_third`: Bang's $\ell_\infty$ plank corollary with bound $1 / 3$.
- `ProbabilityTheory.hoeffding_fin_sum`: two-sided Hoeffding inequality for finite sums of
  independent bounded real random variables.
- Concrete witnesses: `SignCube.exists_isEssentialCover_fin2_witness`,
  `SignCube.exists_isSkewCover_fin3_fin2_witness`, `SignCube.not_isSkewCover_fin1_fin3_witness`,
  `SignCube.hasAtLeastMagnitudes_fin3_witness`,
  `SignCube.not_hasAtLeastMagnitudes_const_one_witness`,
  `ProbabilityTheory.manyMagnitudes_fin2_witness`.

## Source correspondence

Corresponds to `intro.tex` and
`prelim.tex`:

- `\label{def:essential-cover}` (`intro.tex:9-16`) and skew covers (`intro.tex:37`):
  `SignCube.IsEssentialCover` and `SignCube.IsSkewCover` (`PaperLib.Combinatorics.SignCube`),
  witnessed by `SignCube.exists_isEssentialCover_fin2_witness`.
- `\label{prop:skew-cover}` (`intro.tex:39-41`, proved `prelim.tex:47-53`):
  `SignCube.skewCover_card_lower_bound`, witnessed by `SignCube.not_isSkewCover_fin1_fin3_witness`.
- Sum-constant skew cover (`intro.tex:43`): `SignCube.skewCover_sum_const_construction`,
  witnessed by `SignCube.exists_isSkewCover_fin3_fin2_witness`.
- `\label{def:magnitude}` (`prelim.tex:5-7`): `Real.HasMagnitude`, `Real.magnitude`
  (`PaperLib.Probability.Combinatorics.MagnitudeSpread`).
- `\label{def:vector-magnitude}` (`prelim.tex:10-12`): `SignCube.HasAtLeastMagnitudes`,
  `SignCube.hasAtLeastMagnitudes_def`, `SignCube.hasAtLeastMagnitudes_iff`,
  `SignCube.hasAtLeastMagnitudes_iff_exists_subset`, witnessed by
  `SignCube.hasAtLeastMagnitudes_fin3_witness` and
  `SignCube.not_hasAtLeastMagnitudes_const_one_witness`.
- `\label{lem:many-magnitudes}` (`prelim.tex:18-23`):
  `ProbabilityTheory.manyMagnitudes_antiConcentration`, witnessed by
  `ProbabilityTheory.manyMagnitudes_fin2_witness`.
- `\label{lem:row-support}` (`prelim.tex:40-42`): `SignCube.essentialCover_rowSupport_card_le`.
- `\label{lem:bang}` (`prelim.tex:58-61`): `Matrix.bang_lemma_signCube`.
- `\label{cor:bang}` (`prelim.tex:68-71`): `Matrix.bang_cor_linf_one_third`.
- `\label{lem:hoeffding}` (`prelim.tex:91-94`): `ProbabilityTheory.hoeffding_fin_sum`.

## Formalization Notes

None (minor prose index-letter slips in `intro.tex:14,18,37` write $h_n$ or $n$ in place of $h_k$
or $k$ in conditions (E2)–(E3) and the skew-cover discussion; all formal definitions and theorem
statements are mathematically sound as stated).
-/

@[expose] public section

namespace SignCube

open PaperLib

/-! ### Distinct Base-10 Magnitudes, Row Support, and Skew Covers -/

section Magnitudes

/-- Predicate asserting that `v : Fin n → ℝ` has at least `S` nonzero coordinates of distinct
base-10 magnitudes. -/
def HasAtLeastMagnitudes {n : ℕ} (v : Fin n → ℝ) (S : ℕ) : Prop :=
  S ≤ (Real.magnitudeSet v Finset.univ).card

/-- Definitional unfolding of `SignCube.HasAtLeastMagnitudes`. -/
lemma hasAtLeastMagnitudes_def {n : ℕ} (v : Fin n → ℝ) (S : ℕ) :
    HasAtLeastMagnitudes v S = (S ≤ (Real.magnitudeSet v Finset.univ).card) :=
  rfl

/-- Characterization of `SignCube.HasAtLeastMagnitudes`. -/
@[simp, grind =]
lemma hasAtLeastMagnitudes_iff {n : ℕ} (v : Fin n → ℝ) (S : ℕ) :
    HasAtLeastMagnitudes v S ↔ S ≤ (Real.magnitudeSet v Finset.univ).card :=
  Iff.rfl

/-- A vector `v : Fin n → ℝ` satisfies `HasAtLeastMagnitudes v S` if and only if there exists a
subset `t` of `S` indices on which `v` is nonzero and `Real.magnitude ∘ v` is injective. -/
theorem hasAtLeastMagnitudes_iff_exists_subset {n : ℕ} (v : Fin n → ℝ) (S : ℕ) :
    HasAtLeastMagnitudes v S ↔
      ∃ t : Finset (Fin n), t.card = S ∧ (∀ j ∈ t, v j ≠ 0) ∧
        Set.InjOn (fun j ↦ Real.magnitude (v j)) t := by
  rw [hasAtLeastMagnitudes_iff, Real.card_magnitudeSet_ge_iff]
  constructor
  · rintro ⟨t, -, hcard, hv, hinj⟩
    exact ⟨t, hcard, hv, hinj⟩
  · rintro ⟨t, hcard, hv, hinj⟩
    exact ⟨t, Finset.subset_univ t, hcard, hv, hinj⟩

end Magnitudes

section Covers

/-- Every hyperplane in an essential cover of $\{\pm 1\}^n$ by `k` hyperplanes has support of
cardinality at most `2 * k`. -/
theorem essentialCover_rowSupport_card_le {n k : ℕ} {v : Fin k → Fin n → ℝ} {μ : Fin k → ℝ}
    (h : IsEssentialCover v μ) (i : Fin k) :
    (BooleanCube.rowSupport v i).card ≤ 2 * k := by
  simpa using card_rowSupport_le_two_mul h i

/-- Any skew cover of $\{\pm 1\}^n$ (`n > 0`) by `k` hyperplanes satisfies `n / 2 ≤ k`. -/
theorem skewCover_card_lower_bound {n k : ℕ} (hn : 0 < n) {v : Fin k → Fin n → ℝ}
    {μ : Fin k → ℝ} (h : IsSkewCover v μ) :
    (n : ℝ) / 2 ≤ (k : ℝ) := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m => simpa using half_card_le_of_isSkewCover h

/-- For every `n : ℕ`, the `n + 1` hyperplanes $\sum_{j = 0}^{n - 1} x_j = n - 2t$
(`0 ≤ t ≤ n`) form a skew cover of $\{\pm 1\}^n$. -/
theorem skewCover_sum_const_construction (n : ℕ) :
    IsSkewCover (fun (_ : Fin (n + 1)) (_ : Fin n) ↦ (1 : ℝ))
      (fun t : Fin (n + 1) ↦ (n : ℝ) - 2 * (t : ℝ)) :=
  isSkewCover_sum_const n

end Covers

end SignCube

namespace ProbabilityTheory

open MeasureTheory

/-! ### Anti-Concentration for Many Magnitudes and Hoeffding's Inequality -/

section AntiConcentration

/-- **Many-magnitudes anti-concentration inequality**: if `v : Fin n → ℝ` has at least `S > 0`
distinct base-10 magnitudes and each coordinate probability `p i` lies in `[1 / 3, 2 / 3]`, then
for every `α : ℝ` the biased $\{\pm 1\}^n$ measure of $\{w \mid \langle v, w \rangle = \alpha\}$
is at most `(2 / 3) ^ Nat.ceil (S / 2)`. -/
theorem manyMagnitudes_antiConcentration {n S : ℕ} {v : Fin n → ℝ} (hS : 0 < S)
    (hv : SignCube.HasAtLeastMagnitudes v S) (p : Fin n → unitInterval)
    (hp : ∀ i : Fin n, (p i : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ)) (α : ℝ) :
    (biasedSignCubeMeasure (Fin n) p).real {w : Fin n → Bool | v ⬝ᵥ SignCube.vertex w = α} ≤
      (2 / 3 : ℝ) ^ Nat.ceil ((S : ℝ) / 2) := by
  have hcard : S ≤ (Real.magnitudeSet v Finset.univ).card :=
    (SignCube.hasAtLeastMagnitudes_iff v S).mp hv
  have hne : (S + 1) / 2 ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.succ_le_succ hS) (by decide))
  have hceil : Nat.ceil ((S : ℝ) / 2) = (S + 1) / 2 := by
    rw [Nat.ceil_eq_iff hne]
    have hlt : 2 * ((S + 1) / 2 - 1) < S := by omega
    have hle : S ≤ 2 * ((S + 1) / 2) := by omega
    have hlt_r : ((2 * ((S + 1) / 2 - 1) : ℕ) : ℝ) < (S : ℝ) := by exact_mod_cast hlt
    have hle_r : (S : ℝ) ≤ ((2 * ((S + 1) / 2) : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hlt_r hle_r
    exact ⟨by linarith, by linarith⟩
  have hset :
      {w : Fin n → Bool | v ⬝ᵥ SignCube.vertex w = α} =
        {w : Fin n → Bool | v ⬝ᵥ Matrix.bangSignVec w = α} := by
    simp_rw [SignCube.vertex_eq_bangSignVec]
  rw [hset, hceil]
  exact measureReal_dotProduct_bangSignVec_eq_le_of_mem_Icc v hcard p hp α

end AntiConcentration

section Hoeffding

/-- **Hoeffding's inequality** (two-sided tail around expectation): for mutually independent real
random variables `Z j` (`j : Fin l`) almost surely bounded in `[a j, b j]` and any `t > 0`,
`P.real {ω | t ≤ |∑ j : Fin l, Z j ω - ∫ ω', (∑ j : Fin l, Z j ω') ∂P|} ≤`
`2 * Real.exp (-2 * t ^ 2 / ∑ j : Fin l, (b j - a j) ^ 2)`. -/
theorem hoeffding_fin_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {l : ℕ}
    {Z : Fin l → Ω → ℝ} (h_indep : iIndepFun Z P) {a b : Fin l → ℝ}
    (hmeas : ∀ j : Fin l, AEMeasurable (Z j) P)
    (hbdd : ∀ j : Fin l, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (a j) (b j))
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |∑ j : Fin l, Z j ω - ∫ ω', (∑ j : Fin l, Z j ω') ∂P|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ j : Fin l, (b j - a j) ^ 2) :=
  h_indep.measureReal_abs_fintype_sum_sub_integral_ge_le_of_mem_Icc hmeas hbdd ht.le

end Hoeffding

end ProbabilityTheory

namespace Matrix

/-! ### Bang's Lemma and $\ell_\infty$ Plank Corollary -/

section Bang

/-- **Bang's lemma**: for any real symmetric `l × l` matrix `M` with `M i i = 1` for all `i`,
any threshold vector `μ : Fin l → ℝ`, and any `θ ≥ 0`, there exists `eps : Fin l → Bool` such that
`θ ≤ |(M *ᵥ (fun r ↦ θ * SignCube.vertex eps r)) i - μ i|` for all `i : Fin l`. -/
theorem bang_lemma_signCube {l : ℕ} {M : Matrix (Fin l) (Fin l) ℝ} (hM : M.IsSymm)
    (hdiag : ∀ i : Fin l, M i i = 1) (μ : Fin l → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ eps : Fin l → Bool,
      ∀ i : Fin l, θ ≤ |(M *ᵥ (fun r ↦ θ * SignCube.vertex eps r)) i - μ i| := by
  obtain ⟨eps, heps⟩ := hM.exists_bangSignVec_mulVec_sub_ge (fun _ : Fin l ↦ hθ) μ
  refine ⟨eps, fun i ↦ ?_⟩
  have hbi := heps i
  rw [hdiag i, one_mul, ← SignCube.vertex_eq_bangSignVec eps] at hbi
  exact hbi

/-- **Bang's $\ell_\infty$ plank corollary** (bound $1 / 3$): for any `l × m` real matrix `V` with
unit Euclidean-norm rows, `θ ≥ 0` satisfying `θ * ∑ i, |V i j| ≤ 1 / 3` for every column `j`, and
thresholds `μ : Fin l → ℝ`, there exists `y : Fin m → ℝ` with `|y j| ≤ 1 / 3` for all `j` and
`θ ≤ |V i ⬝ᵥ y - μ i|` for all `i`. -/
theorem bang_cor_linf_one_third {l m : ℕ} (V : Matrix (Fin l) (Fin m) ℝ)
    (hrow : ∀ i : Fin l, ∑ j : Fin m, V i j ^ 2 = 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hcol : ∀ j : Fin m, θ * ∑ i : Fin l, |V i j| ≤ 1 / 3) (μ : Fin l → ℝ) :
    ∃ y : Fin m → ℝ, (∀ j : Fin m, |y j| ≤ 1 / 3) ∧ ∀ i : Fin l, θ ≤ |V i ⬝ᵥ y - μ i| :=
  exists_linf_le_and_abs_dotProduct_sub_ge V hθ hrow hcol μ

end Bang

end Matrix

/-! ### Non-Vacuity and Sharpness Witnesses -/

namespace SignCube

open PaperLib

section Witnesses

/-- Non-vacuity witness for `SignCube.IsEssentialCover` and
`SignCube.essentialCover_rowSupport_card_le` on `Fin 2 × Fin 2`. -/
theorem exists_isEssentialCover_fin2_witness :
    ∃ (v : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ),
      IsEssentialCover v μ ∧ ∀ i : Fin 2, (BooleanCube.rowSupport v i).card ≤ 2 * 2 := by
  obtain ⟨v, μ, hcov⟩ := exists_isEssentialCover_fin_two
  exact ⟨v, μ, hcov, fun i ↦ essentialCover_rowSupport_card_le hcov i⟩

/-- Non-vacuity witness for `SignCube.IsSkewCover` and `SignCube.skewCover_card_lower_bound` from
`SignCube.skewCover_sum_const_construction 2`: the `3` hyperplanes `x₀ + x₁ = 2 - 2t`
(`t : Fin 3`) skew-cover $\{\pm 1\}^2$, satisfying `(2 : ℝ) / 2 ≤ 3`. -/
theorem exists_isSkewCover_fin3_fin2_witness :
    let v : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 1
    let μ : Fin 3 → ℝ := fun t ↦ (2 : ℝ) - 2 * (t : ℝ)
    IsSkewCover v μ ∧ (2 : ℝ) / 2 ≤ (3 : ℝ) := by
  intro v μ
  have hskew : IsSkewCover v μ := skewCover_sum_const_construction 2
  exact ⟨hskew, skewCover_card_lower_bound (by decide : 0 < 2) hskew⟩

/-- Lower-bound witness for `SignCube.skewCover_card_lower_bound`: no single hyperplane can
skew-cover $\{\pm 1\}^3$. -/
theorem not_isSkewCover_fin1_fin3_witness (v : Fin 1 → Fin 3 → ℝ) (μ : Fin 1 → ℝ) :
    ¬ IsSkewCover v μ := by
  intro h
  have hle := skewCover_card_lower_bound (by decide : 0 < 3) h
  norm_num at hle

/-- Non-vacuity witness for `SignCube.HasAtLeastMagnitudes`: `![100, 10, 1] : Fin 3 → ℝ` has at
least `3` distinct base-10 magnitudes (`2`, `1`, and `0`). -/
theorem hasAtLeastMagnitudes_fin3_witness :
    HasAtLeastMagnitudes (![100, 10, 1] : Fin 3 → ℝ) 3 := by
  rw [hasAtLeastMagnitudes_iff_exists_subset]
  have hval : ∀ j : Fin 3, Real.magnitude ((![100, 10, 1] : Fin 3 → ℝ) j) = 2 - (j : ℤ) := by
    intro j
    fin_cases j
    · rw [show (![100, 10, 1] : Fin 3 → ℝ) ⟨0, by decide⟩ = (10 : ℝ) ^ (2 : ℤ) by norm_num,
        Real.magnitude_ten_zpow]
      rfl
    · rw [show (![100, 10, 1] : Fin 3 → ℝ) ⟨1, by decide⟩ = (10 : ℝ) ^ (1 : ℤ) by norm_num,
        Real.magnitude_ten_zpow]
      rfl
    · rw [show (![100, 10, 1] : Fin 3 → ℝ) ⟨2, by decide⟩ = (10 : ℝ) ^ (0 : ℤ) by norm_num,
        Real.magnitude_ten_zpow]
      rfl
  refine ⟨Finset.univ, Finset.card_fin 3, fun j _ ↦ ?_, fun j₁ _ j₂ _ heq ↦ ?_⟩
  · fin_cases j <;> norm_num
  · dsimp only at heq
    rw [hval j₁, hval j₂] at heq
    ext
    omega

/-- Sharpness witness for `SignCube.HasAtLeastMagnitudes`: the all-ones vector in `ℝ^3` has `3`
nonzero entries yet does not have `2` distinct magnitudes. -/
theorem not_hasAtLeastMagnitudes_const_one_witness :
    ¬ HasAtLeastMagnitudes (fun _ : Fin 3 ↦ (1 : ℝ)) 2 := by
  rw [hasAtLeastMagnitudes_iff_exists_subset]
  rintro ⟨t, hcard, -, hinj⟩
  have h2 : 1 < t.card := by omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp h2
  have hm_eq : Real.magnitude ((fun _ : Fin 3 ↦ (1 : ℝ)) j₁) =
      Real.magnitude ((fun _ : Fin 3 ↦ (1 : ℝ)) j₂) := rfl
  exact hne (hinj hj₁ hj₂ hm_eq)

end Witnesses

end SignCube

namespace ProbabilityTheory

section Witnesses

/-- Non-vacuity witness for `ProbabilityTheory.manyMagnitudes_antiConcentration`: `v = ![10, 1]`
has at least `2` magnitudes and `p = ![2 / 3, 1 / 2]` lies in `[1 / 3, 2 / 3]`, yielding the
anti-concentration bound `(2 / 3) ^ Nat.ceil ((2 : ℝ) / 2)`. -/
theorem manyMagnitudes_fin2_witness :
    let v : Fin 2 → ℝ := ![10, 1]
    let p : Fin 2 → unitInterval := ![⟨2 / 3, by norm_num⟩, ⟨1 / 2, by norm_num⟩]
    SignCube.HasAtLeastMagnitudes v 2 ∧
      (∀ i : Fin 2, (p i : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ)) ∧
      (biasedSignCubeMeasure (Fin 2) p).real
          {w : Fin 2 → Bool | v ⬝ᵥ SignCube.vertex w = 11} ≤
        (2 / 3 : ℝ) ^ Nat.ceil ((2 : ℝ) / 2) := by
  intro v p
  have hmag : SignCube.HasAtLeastMagnitudes v 2 := by
    rw [SignCube.hasAtLeastMagnitudes_iff]
    exact biasedSignCube_fin2_witness.1.ge
  have hp : ∀ i : Fin 2, (p i : ℝ) ∈ Set.Icc (1 / 3 : ℝ) (2 / 3 : ℝ) :=
    biasedSignCube_fin2_witness.2.1
  exact ⟨hmag, hp, manyMagnitudes_antiConcentration (by decide : 0 < 2) hmag p hp 11⟩

end Witnesses

end ProbabilityTheory
