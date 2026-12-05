module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Xuan-Truong Vu, "Almost
   sure behavior of the zeros of iterated derivatives of random polynomials", arXiv:2307.06788,
   https://arxiv.org/abs/2307.06788v1, DOI: https://doi.org/10.1214/24-ecp596. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06788.Defs
public import PaperLib.Probability.Combinatorics.Decoupling
public import PaperLib.Probability.Concentration.ComplexMultivariateEsseen

import Mathlib.Algebra.Polynomial.Roots

/-!
# Anti-Concentration via Decoupling

This module formalizes Section 2 and Lemma 1.3 of Michelen and Vu (`arXiv:2307.06788`):

- `ctv_decoupling` (`Lemma 2.1`, `\label{lem:CTV}`): Costello–Tao–Vu $2^r$ decoupling inequality.
- `amp_linear_anticoncentration` (`Proposition 2.2`, `\label{prop:anticon-AMP}`): high-dimensional
  linear complex anti-concentration bound $O(n^{-d/2})$ for non-degenerate i.i.d. random vectors in
  $\mathbb{C}^d$.
- `balancedBlock`: residue-class partition of $\{0, \dots, n - 1\}$ into $k$ blocks of sizes
  $\lfloor n/k \rfloor \le |R_i| \le \lceil n/k \rceil$.
- `decouple_consequence` (`Lemma 2.3`, `\label{lem:decouple-consequence}`): multilinear alternating-
  sum product bound $\prod_{i \in [k]} |\sum_{j \in R_i} ((z - Z_j)^{-1} - (z - Z'_j)^{-1})| \le
  2^k$.
- `cor_decouple_consequence` (`Corollary 2.4`, `\label{cor:decouple-consequence}`): pigeonhole
  extraction of a block $R_\ell$ and index subset $I \subseteq [L]$ with $|I| \ge L/k$ where each
  linearized sum has modulus at most $2$.
- `generic_nonDegenerate` (`Fact 2.5`, `\label{fact:generic}`): complex non-degeneracy of
  $((z_m - Z)^{-1} - (z_m - Z')^{-1})_{m=1}^L$ when $\mu$ does not have finite support.
- `small_ball_n2` (`Lemma 1.3`, `\label{lem:small-ball-n2}`): simultaneous $O(n^{-2})$ small-ball
  decay for $L = 2^{k+2} k$ distinct evaluation points.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal Polynomial

namespace Papers.arxiv_2307_06788

/-! ### 1. Lemma 2.1 and Proposition 2.2: Upstream Decoupling and Linear Anti-Concentration -/

/-- **Lemma 2.1** (`\label{lem:CTV}`, Costello–Tao–Vu decoupling): for independent coordinate
variables $(Y_1, \dots, Y_r)$ and an independent copy $(Y'_1, \dots, Y'_r)$ on $(\Omega \times
\Omega, \mathbb{P} \otimes \mathbb{P})$,
$\mathbb{P}(Y \in E) \le \mathbb{P}(\forall \alpha \subseteq [r],\, Y^\alpha \in E)^{1/2^r}$. -/
theorem ctv_decoupling {r : ℕ} {β : Fin r → Type*} [∀ i, MeasurableSpace (β i)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ∀ i : Fin r, Ω → β i} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P)
    {E : Set (∀ i : Fin r, β i)} (hE : MeasurableSet E) :
    P.real {ω | (fun i ↦ Y i ω) ∈ E} ≤
      ((P.prod P).real {q : Ω × Ω | ∀ α : Finset (Fin r),
        decoupledTuple (fun i ↦ Y i q.1) (fun i ↦ Y i q.2) α ∈ E}) ^ ((2 ^ r : ℝ)⁻¹) :=
  ProbabilityTheory.ctv_decoupling_prod_rpow_le hY hind hE

/-- **Proposition 2.2** (`\label{prop:anticon-AMP}`, Angst–Malicet–Poly linear anti-concentration):
for an i.i.d. sequence $(X^m)_{m \ge 0}$ of complex non-degenerate random vectors in $\mathbb{C}^d$
and $r \ge 0$, there exists $C > 0$ such that for all $n \ge 1$ and $x \in \mathbb{C}^d$,
$\mathbb{P}(\forall j,\, \|\sum_{m < n} X^m_j - x_j\| \le r) \le C / n^{d/2}$. -/
theorem amp_linear_anticoncentration {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → (Fin d → ℂ)} (hX_meas : ∀ m, Measurable (X m))
    (hX_indep : iIndepFun X P)
    (hX_ident : ∀ m, IdentDistrib (X m) (X 0) P P)
    (hX_nondeg : IsComplexNonDegenerate P (X 0))
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin d → ℂ,
      P.real {ω | ∀ j : Fin d, ‖(∑ m ∈ Finset.range n, X m ω j) - x j‖ ≤ r} ≤
        C / (n : ℝ) ^ ((d : ℝ) / 2) :=
  ProbabilityTheory.esseen_multivariate_complex_smallBall_le hX_meas hX_indep hX_ident
    hX_nondeg hr

/-! ### 2. Balanced Block Partition, Lemma 2.3, and Corollary 2.4 -/

/-- The $i$-th residue-class block $R_i = \{j < n : j \equiv i \pmod k\}$ partitioning
$\{0, \dots, n - 1\}$ into $k$ disjoint blocks. -/
def balancedBlock (k n : ℕ) (i : Fin k) : Finset ℕ :=
  (Finset.range n).filter (fun j ↦ j % k = i.val)

lemma balancedBlock_subset (k n : ℕ) (i : Fin k) :
    balancedBlock k n i ⊆ Finset.range n :=
  Finset.filter_subset _ _

lemma balancedBlock_pairwiseDisjoint (k n : ℕ) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint (balancedBlock k n) := by
  intro i₁ _ i₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  simp only [balancedBlock, Finset.mem_filter] at hj₁ hj₂
  exact hne (Fin.ext (hj₁.2.symm.trans hj₂.2))

lemma range_subset_iUnion_balancedBlock {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((Finset.range n : Finset ℕ) : Set ℕ) ⊆ ⋃ i : Fin k, (balancedBlock k n i : Set ℕ) := by
  intro j hj
  simp only [Finset.mem_coe, Finset.mem_range] at hj
  refine Set.mem_iUnion.mpr ⟨⟨j % k, Nat.mod_lt j hk⟩, ?_⟩
  simp [balancedBlock, hj]

lemma card_balancedBlock_ge {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (i : Fin k) :
    n / k ≤ (balancedBlock k n i).card := by
  let f : ℕ → ℕ := fun m ↦ m * k + i.val
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ heq
    dsimp only [f] at heq
    have hmul : m₁ * k = m₂ * k := Nat.add_right_cancel heq
    exact Nat.mul_right_cancel hk hmul
  have hsub : (Finset.range (n / k)).image f ⊆ balancedBlock k n i := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hm
    simp only [balancedBlock, Finset.mem_filter, Finset.mem_range, f]
    refine ⟨?_, ?_⟩
    · have hm1 : m + 1 ≤ n / k := hm
      have hmul : (m + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hm1
      have hdiv : (n / k) * k ≤ n := Nat.div_mul_le_self n k
      have hi : i.val < k := i.2
      linarith [show (m + 1) * k = m * k + k by ring]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]
  calc
    n / k = (Finset.range (n / k)).card := (Finset.card_range _).symm
    _ = ((Finset.range (n / k)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (balancedBlock k n i).card := Finset.card_le_card hsub

/-- Hybrid root sequence $Z^\alpha_j$ equal to $Z_j$ when $j \in \bigcup_{i \in \alpha} R_i$ and
$Z'_j$ otherwise. -/
def hybridSample (k n : ℕ) (Z Z' : ℕ → ℂ) (α : Finset (Fin k)) (j : ℕ) : ℂ :=
  if ∃ i ∈ α, j ∈ balancedBlock k n i then Z j else Z' j

/-- **Lemma 2.3** (`\label{lem:decouple-consequence}`): if $|S_n(z; Y_1^\alpha, \dots, Y_k^\alpha)|
\le 1$ (with no poles) for every $\alpha \subseteq [k]$, then
$\prod_{i \in [k]} \left|\sum_{j \in R_i} \left(\frac{1}{z - Z_j} - \frac{1}{z - Z'_j}\right)
\right| \le 2^k$. -/
theorem decouple_consequence {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (Z Z' : ℕ → ℂ) (z : ℂ)
    (hsmall : ∀ α : Finset (Fin k),
      IsSmallOrPole (fun j (_ : Unit) ↦ hybridSample k n Z Z' α j) k n () z) :
    ∏ i : Fin k, ‖∑ j ∈ balancedBlock k n i, ((z - Z j)⁻¹ - (z - Z' j)⁻¹)‖ ≤ (2 : ℝ) ^ k := by
  let f : ℕ → ℂ := fun j ↦ (z - Z j)⁻¹
  let g : ℕ → ℂ := fun j ↦ (z - Z' j)⁻¹
  have hfact := ProbabilityTheory.alternatingSum_powersetCard_prod_eq
    (balancedBlock k n) (balancedBlock_pairwiseDisjoint k n)
    (range_subset_iUnion_balancedBlock hk n) f g
  have hprod_eq :
      (∏ i : Fin k, ∑ j ∈ balancedBlock k n i, ((z - Z j)⁻¹ - (z - Z' j)⁻¹)) =
      (-1 : ℂ) ^ k * ∑ α : Finset (Fin k), (-1 : ℂ) ^ α.card *
        ratDerivRatio (fun j (_ : Unit) ↦ hybridSample k n Z Z' α j) k n () z := by
    have h1 : (∏ i : Fin k, ∑ j ∈ balancedBlock k n i, ((z - Z j)⁻¹ - (z - Z' j)⁻¹)) =
        (-1 : ℂ) ^ k * ∏ i : Fin k, ∑ j ∈ Finset.range n ∩ balancedBlock k n i, (g j - f j) := by
      have hneg : ∀ i : Fin k,
          (∑ j ∈ balancedBlock k n i, ((z - Z j)⁻¹ - (z - Z' j)⁻¹)) =
          (-1 : ℂ) * ∑ j ∈ Finset.range n ∩ balancedBlock k n i, (g j - f j) := by
        intro i
        rw [Finset.inter_eq_right.mpr (balancedBlock_subset k n i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f, g]
        ring
      simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [h1, ← hfact]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    obtain ⟨hz_ne, _⟩ := hsmall α
    rw [ratDerivRatio_eq_sum_powersetCard (fun j (_ : Unit) ↦ hybridSample k n Z Z' α j)
      k n () hz_ne]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hmem : ∃ i ∈ α, j ∈ balancedBlock k n i <;>
      simp [hybridSample, hmem, f, g]
  have hnorm_prod :
      ∏ i : Fin k, ‖∑ j ∈ balancedBlock k n i, ((z - Z j)⁻¹ - (z - Z' j)⁻¹)‖ =
      ‖∑ α : Finset (Fin k), (-1 : ℂ) ^ α.card *
        ratDerivRatio (fun j (_ : Unit) ↦ hybridSample k n Z Z' α j) k n () z‖ := by
    rw [← norm_prod, hprod_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hnorm_prod]
  calc
    ‖∑ α : Finset (Fin k), (-1 : ℂ) ^ α.card *
        ratDerivRatio (fun j (_ : Unit) ↦ hybridSample k n Z Z' α j) k n () z‖ ≤
      ∑ α : Finset (Fin k), ‖(-1 : ℂ) ^ α.card *
        ratDerivRatio (fun j (_ : Unit) ↦ hybridSample k n Z Z' α j) k n () z‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _α : Finset (Fin k), (1 : ℝ) := by
      refine Finset.sum_le_sum fun α _ ↦ ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact (hsmall α).2
    _ = (2 : ℝ) ^ k := by
      simp [Fintype.card_fin]

/-- **Corollary 2.4** (`\label{cor:decouple-consequence}`): if $|S_n(z_m; Y_1^\alpha, \dots,
Y_k^\alpha)| \le 1$ for all $m \in [L]$ and $\alpha \subseteq [k]$, then there exist $\ell \in [k]$
and $I \subseteq [L]$ with $L \le k |I|$ such that for all $m \in I$,
$\left|\sum_{j \in R_\ell} \left(\frac{1}{z_m - Z_j} - \frac{1}{z_m - Z'_j}\right)\right| \le
2$. -/
theorem cor_decouple_consequence {k L : ℕ} (hk : 1 ≤ k) (n : ℕ) (Z Z' : ℕ → ℂ)
    (z : Fin L → ℂ)
    (hsmall : ∀ (m : Fin L) (α : Finset (Fin k)),
      IsSmallOrPole (fun j (_ : Unit) ↦ hybridSample k n Z Z' α j) k n () (z m)) :
    ∃ (ℓ : Fin k) (I : Finset (Fin L)), L ≤ k * I.card ∧
      ∀ m ∈ I, ‖∑ j ∈ balancedBlock k n ℓ, ((z m - Z j)⁻¹ - (z m - Z' j)⁻¹)‖ ≤ 2 := by
  have hex_blk : ∀ m : Fin L, ∃ ℓ : Fin k,
      ‖∑ j ∈ balancedBlock k n ℓ, ((z m - Z j)⁻¹ - (z m - Z' j)⁻¹)‖ ≤ 2 := by
    intro m
    by_contra hnot
    push Not at hnot
    have hprod := decouple_consequence hk n Z Z' (z m) (hsmall m)
    have hgt : (2 : ℝ) ^ k <
        ∏ i : Fin k, ‖∑ j ∈ balancedBlock k n i, ((z m - Z j)⁻¹ - (z m - Z' j)⁻¹)‖ := by
      have h2 : (2 : ℝ) ^ k = ∏ _i : Fin k, (2 : ℝ) := by simp
      rw [h2]
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      exact Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ by positivity)
        (fun i _ ↦ hnot i) Finset.univ_nonempty
    linarith
  choose ℓ_of hℓ_of using hex_blk
  let fiber : Fin k → Finset (Fin L) := fun ℓ ↦ Finset.univ.filter (fun m : Fin L ↦ ℓ_of m = ℓ)
  have hsum_card : ∑ ℓ : Fin k, (fiber ℓ).card = L := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := ℓ_of) (s := (Finset.univ : Finset (Fin L)))
      (t := (Finset.univ : Finset (Fin k))) (fun m _ ↦ Finset.mem_univ _)
    simpa [fiber] using hpart.symm
  by_contra hnot_pigeon
  push Not at hnot_pigeon
  have hsum_lt : ∑ ℓ : Fin k, k * (fiber ℓ).card < ∑ _ℓ : Fin k, L := by
    have hk_ne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ℓ _ ↦ ?_
    by_contra hle
    obtain ⟨m, hm, hgt⟩ := hnot_pigeon ℓ (fiber ℓ) (Nat.le_of_not_lt hle)
    have h_eq : ℓ_of m = ℓ := (Finset.mem_filter.mp hm).2
    rw [← h_eq] at hgt
    exact not_le_of_gt hgt (hℓ_of m)
  rw [← Finset.mul_sum, hsum_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-! ### 3. Fact 2.5: Complex Non-Degeneracy of Two-Sample Cauchy Differences -/

/-- **Fact 2.5** (`\label{fact:generic}`): if $\mu$ does not have finite support, $w_0, \dots,
w_{d-1} \in \mathbb{C}$ are pairwise distinct, and $Z_0, Z_1$ are independent samples from $\mu$,
then $((w_m - Z_0)^{-1} - (w_m - Z_1)^{-1})_{m < d}$ is complex non-degenerate. -/
theorem generic_nonDegenerate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hfin : ¬ HasFiniteSupport μ)
    {Z0 Z1 : Ω → ℂ} (hZ0_meas : Measurable Z0) (hZ1_meas : Measurable Z1)
    (hindep : IndepFun Z0 Z1 P) (hZ0_law : P.map Z0 = μ) (hZ1_law : P.map Z1 = μ)
    {d : ℕ} {w : Fin d → ℂ} (hw : Function.Injective w) :
    IsComplexNonDegenerate P
      (fun ω (m : Fin d) ↦ (w m - Z0 ω)⁻¹ - (w m - Z1 ω)⁻¹) := by
  intro α β hα0
  by_contra hge
  push Not at hge
  let E : Set Ω :=
    {ω | ∑ m : Fin d, α m * ((w m - Z0 ω)⁻¹ - (w m - Z1 ω)⁻¹) = β}
  have hE_meas : MeasurableSet E := by
    have hm : Measurable (fun ω ↦
        ∑ m : Fin d, α m * ((w m - Z0 ω)⁻¹ - (w m - Z1 ω)⁻¹)) := by
      refine Finset.measurable_sum _ fun m _ ↦ measurable_const.mul ?_
      exact ((measurable_const.sub hZ0_meas).inv).sub ((measurable_const.sub hZ1_meas).inv)
    exact (measurableSet_singleton β).preimage hm
  have hP_E : P E = 1 := by
    have hle1 : P.real E ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using measure_mono (μ := P) (Set.subset_univ E))
    have heq1 : P.real E = 1 := le_antisymm hle1 hge
    rw [Measure.real, ENNReal.toReal_eq_one_iff] at heq1
    exact heq1
  have hP_Ec : P Eᶜ = 0 := by
    rw [prob_compl_eq_one_sub hE_meas, hP_E]
    simp
  let Bad : Set (ℂ × ℂ) :=
    {p | ∑ m : Fin d, α m * ((w m - p.1)⁻¹ - (w m - p.2)⁻¹) ≠ β}
  have hBad_meas : MeasurableSet Bad := by
    have hm : Measurable (fun p : ℂ × ℂ ↦
        ∑ m : Fin d, α m * ((w m - p.1)⁻¹ - (w m - p.2)⁻¹)) := by
      refine Finset.measurable_sum _ fun m _ ↦ measurable_const.mul ?_
      exact ((measurable_const.sub measurable_fst).inv).sub
        ((measurable_const.sub measurable_snd).inv)
    exact ((measurableSet_singleton β).preimage hm).compl
  have hmap_prod : P.map (fun ω ↦ (Z0 ω, Z1 ω)) = μ.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ0_meas.aemeasurable
      hZ1_meas.aemeasurable).mp hindep, hZ0_law, hZ1_law]
  have hBad_null : (μ.prod μ) Bad = 0 := by
    rw [← hmap_prod, Measure.map_apply (hZ0_meas.prodMk hZ1_meas) hBad_meas]
    have hpre : (fun ω ↦ (Z0 ω, Z1 ω)) ⁻¹' Bad = Eᶜ := rfl
    rw [hpre, hP_Ec]
  have hae_y : ∀ᵐ y : ℂ ∂μ, μ {x : ℂ | (x, y) ∈ Bad} = 0 := by
    have hswap_null : (μ.prod μ) (Prod.swap ⁻¹' Bad) = 0 := by
      rw [← Measure.map_apply measurable_swap hBad_meas, Measure.prod_swap, hBad_null]
    have h1 := (Measure.measure_prod_null (measurable_swap hBad_meas)).mp hswap_null
    filter_upwards [h1] with y hy
    exact hy
  obtain ⟨y, hy⟩ := hae_y.exists
  let β' : ℂ := β + ∑ m : Fin d, α m * (w m - y)⁻¹
  let Q : ℂ[X] :=
    (∑ m : Fin d, Polynomial.C (α m) *
      ∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (w j))) +
    Polynomial.C β' * ∏ j : Fin d, (Polynomial.X - Polynomial.C (w j))
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hα0
    have heval_m₀ : Q.eval (w m₀) ≠ 0 := by
      have hterm2 : (Polynomial.C β' * ∏ j : Fin d, (Polynomial.X - Polynomial.C (w j))).eval
          (w m₀) = 0 := by
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hzero : ∏ j : Fin d, (Polynomial.X - Polynomial.C (w j)).eval (w m₀) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp)
        rw [hzero, mul_zero]
      have hterm1 : (∑ m : Fin d, Polynomial.C (α m) *
          ∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (w j))).eval (w m₀) =
          α m₀ * ∏ j ∈ Finset.univ.erase m₀, (w m₀ - w j) := by
        rw [← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom (w m₀))]
        rw [Finset.sum_eq_single m₀]
        · simp [Polynomial.eval_prod]
        · intro m _ hne
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod]
          have hmem : m₀ ∈ Finset.univ.erase m :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₀⟩
          have hzero : ∏ j ∈ Finset.univ.erase m,
              (Polynomial.X - Polynomial.C (w j)).eval (w m₀) = 0 :=
            Finset.prod_eq_zero hmem (by simp)
          rw [hzero, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ m₀))
      rw [Polynomial.eval_add, hterm1, hterm2, add_zero]
      refine mul_ne_zero hm₀ (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
      have hjne : j ≠ m₀ := (Finset.mem_erase.mp hj).1
      exact sub_ne_zero.mpr fun heq ↦ hjne (hw heq.symm)
    intro hQ0
    rw [hQ0, Polynomial.eval_zero] at heval_m₀
    exact heval_m₀ rfl
  let F : Finset ℂ := Finset.univ.image w ∪ Q.roots.toFinset
  have hsub : ((F : Set ℂ))ᶜ ⊆ {x : ℂ | (x, y) ∈ Bad} := by
    intro x hx
    simp only [Set.mem_compl_iff, Finset.mem_coe, F, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne,
      Polynomial.IsRoot.def, not_or, not_exists] at hx
    obtain ⟨hx_w, hx_Q⟩ := hx
    intro heq_β
    have hsum_β' : ∑ m : Fin d, α m * (w m - x)⁻¹ = β' := by
      dsimp only [β']
      have hsplit : ∑ m : Fin d, α m * ((w m - x)⁻¹ - (w m - y)⁻¹) =
          (∑ m : Fin d, α m * (w m - x)⁻¹) - ∑ m : Fin d, α m * (w m - y)⁻¹ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsplit] at heq_β
      exact sub_eq_iff_eq_add.mp heq_β
    have hprod_ne : ∏ j : Fin d, (x - w j) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      exact sub_ne_zero.mpr fun hxj ↦ hx_w j hxj.symm
    have hQ_eval_x : Q.eval x =
        -(∏ j : Fin d, (x - w j)) * (∑ m : Fin d, α m * (w m - x)⁻¹ - β') := by
      dsimp only [Q]
      rw [Polynomial.eval_add, ← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom x)]
      have hterm : ∀ m : Fin d,
          (Polynomial.evalRingHom x)
            (Polynomial.C (α m) * ∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (w j))) =
          -(∏ j : Fin d, (x - w j)) * (α m * (w m - x)⁻¹) := by
        intro m
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have hxm_ne : x - w m ≠ 0 := sub_ne_zero.mpr fun hxm ↦ hx_w m hxm.symm
        have herase : ∏ j : Fin d, (x - w j) =
            (x - w m) * ∏ j ∈ Finset.univ.erase m, (x - w j) :=
          (Finset.mul_prod_erase Finset.univ (fun j ↦ x - w j) (Finset.mem_univ m)).symm
        have hinv : (w m - x)⁻¹ = -((x - w m)⁻¹) := by
          rw [← neg_sub x (w m), inv_neg]
        have hcancel : (x - w m) * (x - w m)⁻¹ = 1 := mul_inv_cancel₀ hxm_ne
        rw [herase, hinv]
        calc
          α m * ∏ j ∈ Finset.univ.erase m, (x - w j) =
              α m * ((x - w m) * (x - w m)⁻¹) *
                ∏ j ∈ Finset.univ.erase m, (x - w j) := by
            rw [hcancel, mul_one]
          _ = -((x - w m) * ∏ j ∈ Finset.univ.erase m, (x - w j)) *
                (α m * -((x - w m)⁻¹)) := by ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [hsum_β', sub_self, mul_zero] at hQ_eval_x
    exact hx_Q hQ_eval_x
  have hμ_F : μ (F : Set ℂ)ᶜ = 0 := measure_mono_null hsub hy
  exact hfin ((hasFiniteSupport_def μ).mpr ⟨F, hμ_F⟩)

/-! ### 4. Lemma 1.3: Simultaneous Small-Ball Bound $O(n^{-2})$ -/

private lemma iIndepFun_blocks_comp
    {ι κ Ω α : Type*} {γ : ι → Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [∀ i, MeasurableSpace (γ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : κ → Ω → α} (hZ_meas : ∀ j, Measurable (Z j)) (hZ_indep : iIndepFun Z P)
    {S : ι → Set κ} (hdisj : (Set.univ : Set ι).PairwiseDisjoint S)
    (φ : (i : ι) → (S i → α) → γ i) (hφ_meas : ∀ i, Measurable (φ i)) :
    iIndepFun (fun (i : ι) (ω : Ω) ↦ φ i (fun j : S i ↦ Z j.1 ω)) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s f hf
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    have hdisj_union : Disjoint (S i₀) (⋃ i ∈ s, S i) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      rw [Set.disjoint_iUnion_right]
      intro his
      have hne : i₀ ≠ i := fun heq ↦ hi₀ (heq ▸ his)
      exact hdisj (Set.mem_univ i₀) (Set.mem_univ i) hne
    have hind_pair := hZ_indep.indepFun_set (S i₀) (⋃ i ∈ s, S i) hdisj_union hZ_meas
    let T := ⋃ i ∈ s, S i
    let ψ : (T → α) → (∀ i : s, γ i.1) := fun u (i : s) ↦
      φ i.1 (fun j : S i.1 ↦ u ⟨j.1, Set.mem_biUnion i.2 j.2⟩)
    have hψ_meas : Measurable ψ := Measurable.of_eval fun i : s ↦
      (hφ_meas i.1).comp (Measurable.of_eval fun j : S i.1 ↦ measurable_pi_apply _)
    have hcomp := hind_pair.comp (hφ_meas i₀) hψ_meas
    let E₀ : Set (γ i₀) := f i₀
    let E_rest : Set (∀ i : s, γ i.1) := Set.univ.pi (fun i : s ↦ f i.1)
    have hE₀ : MeasurableSet E₀ := hf i₀ (Finset.mem_insert_self i₀ s)
    have hE_rest : MeasurableSet E_rest :=
      MeasurableSet.univ_pi fun i : s ↦ hf i.1 (Finset.mem_insert_of_mem i.2)
    have hinter_eq : (⋂ i ∈ insert i₀ s, (fun ω ↦ φ i (fun j : S i ↦ Z j.1 ω)) ⁻¹' f i) =
        ((φ i₀ ∘ fun ω (j : S i₀) ↦ Z j.1 ω) ⁻¹' E₀) ∩
          ((ψ ∘ fun ω (j : T) ↦ Z j.1 ω) ⁻¹' E_rest) := by
      ext ω
      simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left, Set.mem_inter_iff,
        Set.mem_preimage, Function.comp_apply, E₀, E_rest, Set.mem_pi, Set.mem_univ,
        forall_true_left, ψ, Set.mem_iInter, Subtype.forall]
    have hrest_eq : ((ψ ∘ fun ω (j : T) ↦ Z j.1 ω) ⁻¹' E_rest) =
        ⋂ i ∈ s, (fun ω ↦ φ i (fun j : S i ↦ Z j.1 ω)) ⁻¹' f i := by
      ext ω
      simp only [Set.mem_preimage, Function.comp_apply, E_rest, Set.mem_pi, Set.mem_univ,
        forall_true_left, ψ, Set.mem_iInter, Subtype.forall]
    rw [hinter_eq, hcomp.measure_inter_preimage_eq_mul E₀ E_rest hE₀ hE_rest, hrest_eq,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.prod_insert hi₀]
    rfl

private lemma iIndepFun_restrict_balancedBlock
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P) (k n : ℕ) :
    iIndepFun (fun (i : Fin k) (ω : Ω) (j : {j : ℕ // j ∈ balancedBlock k n i}) ↦ Z j.1 ω) P := by
  have hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint
      (fun i ↦ (balancedBlock k n i : Set ℕ)) := by
    intro i₁ _ i₂ _ hne
    exact Finset.disjoint_coe.mpr (balancedBlock_pairwiseDisjoint k n
      (Set.mem_univ i₁) (Set.mem_univ i₂) hne)
  have hmeas_id_blk :
      ∀ i : Fin k, Measurable (fun x : {j : ℕ // j ∈ balancedBlock k n i} → ℂ ↦ x) :=
    fun _ ↦ Measurable.of_eval fun j ↦ measurable_pi_apply j
  exact iIndepFun_blocks_comp hZ_meas hZ_indep hdisj
    (fun (i : Fin k) (x : {j : ℕ // j ∈ balancedBlock k n i} → ℂ) ↦ x)
    hmeas_id_blk

private lemma prod_real_sum_eq_of_iid {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → (Fin d → ℂ)}
    (hX_meas : ∀ m, Measurable (X m)) (hY_meas : ∀ m, Measurable (Y m))
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hX_ident : ∀ m, IdentDistrib (X m) (X 0) P P)
    (hY_ident : ∀ m, IdentDistrib (Y m) (X 0) P P)
    (M : ℕ) (r : ℝ) :
    P.real {ω | ∀ j : Fin d, ‖∑ m ∈ Finset.range M, X m ω j‖ ≤ r} =
      P.real {ω | ∀ j : Fin d, ‖∑ m ∈ Finset.range M, Y m ω j‖ ≤ r} := by
  let μ₀ : Measure (Fin d → ℂ) := P.map (X 0)
  have hlaw_X : P.map (fun ω (m : Fin M) ↦ X m.1 ω) = Measure.pi (fun _ : Fin M ↦ μ₀) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply (Measurable.of_eval fun m : Fin M ↦ hX_meas m.1)
      (MeasurableSet.univ_pi hs)]
    have hpre : (fun ω (m : Fin M) ↦ X m.1 ω) ⁻¹' (Set.univ.pi s) =
        ⋂ m ∈ (Finset.univ : Finset (Fin M)), X m.1 ⁻¹' s m := by
      ext ω; simp
    rw [hpre, (hX_indep.precomp Fin.val_injective).measure_inter_preimage_eq_mul
      Finset.univ (fun m _ ↦ hs m)]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hid := (hX_ident m.1).measure_mem_eq (hs m)
    rw [hid, Measure.map_apply (hX_meas 0) (hs m)]
  have hlaw_Y : P.map (fun ω (m : Fin M) ↦ Y m.1 ω) = Measure.pi (fun _ : Fin M ↦ μ₀) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply (Measurable.of_eval fun m : Fin M ↦ hY_meas m.1)
      (MeasurableSet.univ_pi hs)]
    have hpre : (fun ω (m : Fin M) ↦ Y m.1 ω) ⁻¹' (Set.univ.pi s) =
        ⋂ m ∈ (Finset.univ : Finset (Fin M)), Y m.1 ⁻¹' s m := by
      ext ω; simp
    rw [hpre, (hY_indep.precomp Fin.val_injective).measure_inter_preimage_eq_mul
      Finset.univ (fun m _ ↦ hs m)]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hid := (hY_ident m.1).measure_mem_eq (hs m)
    rw [hid, Measure.map_apply (hX_meas 0) (hs m)]
  let S : Set (Fin M → Fin d → ℂ) :=
    {v | ∀ j : Fin d, ‖∑ m : Fin M, v m j‖ ≤ r}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ j : Fin d, {v : Fin M → Fin d → ℂ | ‖∑ m : Fin M, v m j‖ ≤ r} := by
      ext v; simp [S]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    have hm : Measurable (fun v : Fin M → Fin d → ℂ ↦ ‖∑ m : Fin M, v m j‖) :=
      (Finset.measurable_sum _ fun m _ ↦
        (measurable_pi_apply j).comp (measurable_pi_apply m)).norm
    exact measurableSet_le hm measurable_const
  have hpre_X : {ω | ∀ j : Fin d, ‖∑ m ∈ Finset.range M, X m ω j‖ ≤ r} =
      (fun ω (m : Fin M) ↦ X m.1 ω) ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    refine forall_congr' fun j ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range]
  have hpre_Y : {ω | ∀ j : Fin d, ‖∑ m ∈ Finset.range M, Y m ω j‖ ≤ r} =
      (fun ω (m : Fin M) ↦ Y m.1 ω) ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    refine forall_congr' fun j ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hpre_X, hpre_Y, measureReal_def, measureReal_def,
    ← Measure.map_apply (Measurable.of_eval fun m : Fin M ↦ hX_meas m.1) hS_meas,
    ← Measure.map_apply (Measurable.of_eval fun m : Fin M ↦ hY_meas m.1) hS_meas,
    hlaw_X, hlaw_Y]

private lemma isSmallOrPole_congr_range
    {Ω₁ Ω₂ : Type*} (Z₁ : ℕ → Ω₁ → ℂ) (Z₂ : ℕ → Ω₂ → ℂ) (k n : ℕ)
    (ω₁ : Ω₁) (ω₂ : Ω₂) (w : ℂ)
    (hcongr : ∀ j ∈ Finset.range n, Z₁ j ω₁ = Z₂ j ω₂) :
    IsSmallOrPole Z₁ k n ω₁ w ↔ IsSmallOrPole Z₂ k n ω₂ w := by
  have hP : (randPoly Z₁ n ω₁).eval w = (randPoly Z₂ n ω₂).eval w := by
    rw [eval_randPoly, eval_randPoly]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [hcongr j hj]
  have hQ : (iteratedDerivPoly Z₁ k n ω₁).eval w = (iteratedDerivPoly Z₂ k n ω₂).eval w := by
    rw [iteratedDerivPoly_eq_factorial_mul_sum, iteratedDerivPoly_eq_factorial_mul_sum,
      Polynomial.eval_mul, Polynomial.eval_mul]
    congr 1
    rw [← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom w),
      map_sum (Polynomial.evalRingHom w)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [hcongr j (Finset.sdiff_subset hj)]
  have hrat : ratDerivRatio Z₁ k n ω₁ w = ratDerivRatio Z₂ k n ω₂ w := by
    rw [ratDerivRatio_def, ratDerivRatio_def, hP, hQ]
  rw [isSmallOrPole_def, isSmallOrPole_def, hrat]
  constructor
  · rintro ⟨hne, hle⟩
    exact ⟨fun j hj ↦ hcongr j hj ▸ hne j hj, hle⟩
  · rintro ⟨hne, hle⟩
    exact ⟨fun j hj ↦ (hcongr j hj).symm ▸ hne j hj, hle⟩

/-- **Lemma 1.3** (`\label{lem:small-ball-n2}`): if $\mu$ does not have finite support, $k \ge 1$,
$L = 2^{k+2} k$, and $(z_0, \dots, z_{L-1}) \in \mathbb{C}^L$ are pairwise distinct, then there
exists $C > 0$ such that for all $n \ge 1$,
$\mathbb{P}(\forall m \in [L],\, |S_n(z_m)| \le 1) \le C / n^2$. -/
theorem small_ball_n2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (hfin : ¬ HasFiniteSupport (P.map (Z 0)))
    {k : ℕ} (hk : 1 ≤ k)
    {z : Fin (decouplingDim k) → ℂ} (hz : Function.Injective z) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      P.real {ω | ∀ m : Fin (decouplingDim k), IsSmallOrPole Z k n ω (z m)} ≤ C / (n : ℝ) ^ 2 := by
  let L : ℕ := decouplingDim k
  let d : ℕ := 2 ^ (k + 2)
  have hL_eq : L = d * k := decouplingDim_def k
  have hd_pos : 1 ≤ d := Nat.one_le_two_pow
  let μ : Measure ℂ := P.map (Z 0)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Measure.map_apply (hZ_meas 0) MeasurableSet.univ]⟩
  let P2 : Measure (Ω × Ω) := P.prod P
  let X_full : (Fin d → Fin L) → ℕ → (Ω × Ω) → (Fin d → ℂ) :=
    fun ι m q r ↦ (z (ι r) - Z m q.1)⁻¹ - (z (ι r) - Z m q.2)⁻¹
  have hX_meas : ∀ ι m, Measurable (X_full ι m) := fun ι m ↦
    Measurable.of_eval fun r ↦
      ((measurable_const.sub ((hZ_meas m).comp measurable_fst)).inv).sub
        ((measurable_const.sub ((hZ_meas m).comp measurable_snd)).inv)
  have hX_indep : ∀ ι, iIndepFun (X_full ι) P2 := by
    intro ι
    have hZ_prod := hZ_indep.prod_bool hZ_meas hZ_meas hZ_indep
    have hdisj : (Set.univ : Set ℕ).PairwiseDisjoint
        (fun m : ℕ ↦ ({(false, m), (true, m)} : Set (Bool × ℕ))) := by
      intro m₁ _ m₂ _ hne
      simp only [Set.disjoint_left, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro ⟨b, j⟩ (h1 | h1) (h2 | h2) <;> injection h1 with _ hm1 <;> injection h2 with _ hm2 <;>
        exact hne (hm1.symm.trans hm2)
    let g : (m : ℕ) → ({p : Bool × ℕ // p ∈ ({(false, m), (true, m)} : Set (Bool × ℕ))} → ℂ) →
        (Fin d → ℂ) :=
      fun m u r ↦
        (z (ι r) - u ⟨(false, m), Set.mem_insert _ _⟩)⁻¹ -
          (z (ι r) - u ⟨(true, m), Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩)⁻¹
    have hg_meas : ∀ m, Measurable (g m) := fun m ↦
      Measurable.of_eval fun r ↦
        ((measurable_const.sub (measurable_pi_apply _)).inv).sub
          ((measurable_const.sub (measurable_pi_apply _)).inv)
    have hpi := iIndepFun_blocks_comp (fun p ↦ by cases p.1 <;> fun_prop) hZ_prod hdisj g hg_meas
    have heq : (fun (m : ℕ) (q : Ω × Ω) ↦ g m
        (fun p : {p : Bool × ℕ // p ∈ ({(false, m), (true, m)} : Set (Bool × ℕ))} ↦
          if p.1.1 then Z p.1.2 q.2 else Z p.1.2 q.1)) = X_full ι := by
      ext m q r
      simp [g, X_full]
    rwa [← heq]
  have hX_ident : ∀ ι m, IdentDistrib (X_full ι m) (X_full ι 0) P2 P2 := by
    intro ι m
    have hZ_prod := hZ_indep.prod_bool hZ_meas hZ_meas hZ_indep
    have hind_m : IndepFun (fun q : Ω × Ω ↦ Z m q.1) (fun q : Ω × Ω ↦ Z m q.2) P2 := by
      simpa using hZ_prod.indepFun (i := (false, m)) (j := (true, m)) (by simp)
    have hind_0 : IndepFun (fun q : Ω × Ω ↦ Z 0 q.1) (fun q : Ω × Ω ↦ Z 0 q.2) P2 := by
      simpa using hZ_prod.indepFun (i := (false, 0)) (j := (true, 0)) (by simp)
    let f_m : Ω × Ω → ℂ × ℂ := fun q ↦ (Z m q.1, Z m q.2)
    have hf_m : Measurable f_m :=
      ((hZ_meas m).comp measurable_fst).prodMk ((hZ_meas m).comp measurable_snd)
    let f_0 : Ω × Ω → ℂ × ℂ := fun q ↦ (Z 0 q.1, Z 0 q.2)
    have hf_0 : Measurable f_0 :=
      ((hZ_meas 0).comp measurable_fst).prodMk ((hZ_meas 0).comp measurable_snd)
    have hlaw_m : P2.map f_m = μ.prod μ := by
      change P2.map (fun q : Ω × Ω ↦ ((Z m ∘ Prod.fst) q, (Z m ∘ Prod.snd) q)) = μ.prod μ
      rw [(indepFun_iff_map_prod_eq_prod_map_map ((hZ_meas m).comp measurable_fst).aemeasurable
        ((hZ_meas m).comp measurable_snd).aemeasurable).mp hind_m]
      have h1 : P2.map (fun q : Ω × Ω ↦ Z m q.1) = μ := by
        change (P.prod P).map (Z m ∘ Prod.fst) = μ
        rw [← Measure.map_map (hZ_meas m) measurable_fst, Measure.map_fst_prod, measure_univ,
          one_smul, (hZ_ident m).map_eq]
      have h2 : P2.map (fun q : Ω × Ω ↦ Z m q.2) = μ := by
        change (P.prod P).map (Z m ∘ Prod.snd) = μ
        rw [← Measure.map_map (hZ_meas m) measurable_snd, Measure.map_snd_prod, measure_univ,
          one_smul, (hZ_ident m).map_eq]
      rw [show Measure.map (Z m ∘ Prod.fst) P2 = μ from h1,
        show Measure.map (Z m ∘ Prod.snd) P2 = μ from h2]
    have hlaw_0 : P2.map f_0 = μ.prod μ := by
      change P2.map (fun q : Ω × Ω ↦ ((Z 0 ∘ Prod.fst) q, (Z 0 ∘ Prod.snd) q)) = μ.prod μ
      rw [(indepFun_iff_map_prod_eq_prod_map_map ((hZ_meas 0).comp measurable_fst).aemeasurable
        ((hZ_meas 0).comp measurable_snd).aemeasurable).mp hind_0]
      have h1 : P2.map (fun q : Ω × Ω ↦ Z 0 q.1) = μ := by
        change (P.prod P).map (Z 0 ∘ Prod.fst) = μ
        rw [← Measure.map_map (hZ_meas 0) measurable_fst, Measure.map_fst_prod, measure_univ,
          one_smul]
      have h2 : P2.map (fun q : Ω × Ω ↦ Z 0 q.2) = μ := by
        change (P.prod P).map (Z 0 ∘ Prod.snd) = μ
        rw [← Measure.map_map (hZ_meas 0) measurable_snd, Measure.map_snd_prod, measure_univ,
          one_smul]
      rw [show Measure.map (Z 0 ∘ Prod.fst) P2 = μ from h1,
        show Measure.map (Z 0 ∘ Prod.snd) P2 = μ from h2]
    let φ : ℂ × ℂ → (Fin d → ℂ) := fun p r ↦ (z (ι r) - p.1)⁻¹ - (z (ι r) - p.2)⁻¹
    have hφ_meas : Measurable φ := Measurable.of_eval fun r ↦
      ((measurable_const.sub measurable_fst).inv).sub ((measurable_const.sub measurable_snd).inv)
    refine ⟨(hX_meas ι m).aemeasurable, (hX_meas ι 0).aemeasurable, ?_⟩
    have heq_m : X_full ι m = φ ∘ f_m := rfl
    have heq_0 : X_full ι 0 = φ ∘ f_0 := rfl
    rw [heq_m, heq_0, ← Measure.map_map hφ_meas hf_m, ← Measure.map_map hφ_meas hf_0,
      hlaw_m, hlaw_0]
  let InjMap := {ι : Fin d → Fin L // Function.Injective ι}
  have hC_ι : ∀ ι : InjMap, ∃ C_ι : ℝ, 0 < C_ι ∧ ∀ (M : ℕ), 1 ≤ M →
      P2.real {q | ∀ r : Fin d, ‖∑ m ∈ Finset.range M, X_full ι.1 m q r‖ ≤ 2} ≤
        C_ι / (M : ℝ) ^ ((d : ℝ) / 2) := by
    intro ι
    have hZ_prod := hZ_indep.prod_bool hZ_meas hZ_meas hZ_indep
    have hind0 : IndepFun (fun q : Ω × Ω ↦ Z 0 q.1) (fun q : Ω × Ω ↦ Z 0 q.2) P2 := by
      simpa using hZ_prod.indepFun (i := (false, 0)) (j := (true, 0)) (by simp)
    have hlaw1 : P2.map (fun q : Ω × Ω ↦ Z 0 q.1) = μ := by
      change (P.prod P).map (Z 0 ∘ Prod.fst) = μ
      rw [← Measure.map_map (hZ_meas 0) measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul]
    have hlaw2 : P2.map (fun q : Ω × Ω ↦ Z 0 q.2) = μ := by
      change (P.prod P).map (Z 0 ∘ Prod.snd) = μ
      rw [← Measure.map_map (hZ_meas 0) measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul]
    have hnondeg : IsComplexNonDegenerate P2 (X_full ι.1 0) :=
      generic_nonDegenerate hfin ((hZ_meas 0).comp measurable_fst)
        ((hZ_meas 0).comp measurable_snd) hind0 hlaw1 hlaw2 (hz.comp ι.2)
    obtain ⟨C_ι, hC_pos, hC⟩ := amp_linear_anticoncentration (hX_meas ι.1) (hX_indep ι.1)
      (hX_ident ι.1) hnondeg (by norm_num : (0 : ℝ) ≤ 2)
    exact ⟨C_ι, hC_pos, fun M hM ↦ by simpa using hC M hM 0⟩
  choose C_of hC_pos hC_bound using hC_ι
  let C₀ : ℝ := (k : ℝ) * ((Fintype.card InjMap : ℝ) + 1) * (1 + ∑ ι : InjMap, C_of ι)
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ ∑ ι : InjMap, C_of ι := Finset.sum_nonneg fun ι _ ↦ (hC_pos ι).le
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  let C_big : ℝ := max ((k * (2 * k) : ℝ) ^ 2)
    (C₀ ^ ((2 ^ k : ℝ)⁻¹) * ((2 * k : ℝ) ^ 2))
  have hC_big_pos : 0 < C_big := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_big, hC_big_pos, fun n hn ↦ ?_⟩
  by_cases hn_small : n < 2 * k
  · have hn_le : (n : ℝ) ≤ (k * (2 * k) : ℝ) := by
      have hn1 : (n : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast hn_small.le
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq_le : (n : ℝ) ^ 2 ≤ C_big :=
      le_trans (pow_le_pow_left₀ hn_pos.le hn_le 2) (le_max_left _ _)
    have hprob_le1 : P.real {ω | ∀ m : Fin L, IsSmallOrPole Z k n ω (z m)} ≤ 1 := by
      rw [Measure.real]
      have hle : P {ω | ∀ m : Fin L, IsSmallOrPole Z k n ω (z m)} ≤ P Set.univ :=
        measure_mono (Set.subset_univ _)
      rw [measure_univ] at hle
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    calc
      P.real {ω | ∀ m : Fin L, IsSmallOrPole Z k n ω (z m)} ≤ 1 := hprob_le1
      _ = (n : ℝ) ^ 2 / (n : ℝ) ^ 2 := (div_self (by positivity)).symm
      _ ≤ C_big / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hsq_le (by positivity)
  · push Not at hn_small
    let Y : ∀ i : Fin k, Ω → ({j : ℕ // j ∈ balancedBlock k n i} → ℂ) :=
      fun i ω j ↦ Z j.1 ω
    have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
      Measurable.of_eval fun j : {j : ℕ // j ∈ balancedBlock k n i} ↦ hZ_meas j.1
    have hY_indep : iIndepFun Y P := iIndepFun_restrict_balancedBlock hZ_meas hZ_indep k n
    let decode : (∀ i : Fin k, {j : ℕ // j ∈ balancedBlock k n i} → ℂ) → ℕ → ℂ :=
      fun y j ↦
        if h : ∃ i : Fin k, j ∈ balancedBlock k n i then y h.choose ⟨j, h.choose_spec⟩ else 0
    have hdecode_eval : ∀ (y : ∀ i : Fin k, {j : ℕ // j ∈ balancedBlock k n i} → ℂ)
        (i : Fin k) (j : ℕ) (hj : j ∈ balancedBlock k n i),
        decode y j = y i ⟨j, hj⟩ := by
      intro y i j hj
      have hex : ∃ i' : Fin k, j ∈ balancedBlock k n i' := ⟨i, hj⟩
      have hi_eq : hex.choose = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (balancedBlock_pairwiseDisjoint k n
          (Set.mem_univ hex.choose) (Set.mem_univ i) hne) hex.choose_spec hj
      subst hi_eq
      simp [decode, hex]
    let E : Set (∀ i : Fin k, {j : ℕ // j ∈ balancedBlock k n i} → ℂ) :=
      {y | ∀ m : Fin L, IsSmallOrPole (fun j (_ : Unit) ↦ decode y j) k n () (z m)}
    have hE_meas : MeasurableSet E := by
      have heq : E = ⋂ m : Fin L,
          {y | IsSmallOrPole (fun j (_ : Unit) ↦ decode y j) k n () (z m)} := by
        ext y; simp [E]
      rw [heq]
      refine MeasurableSet.iInter fun m ↦ ?_
      have hm1 : MeasurableSet
          {y : ∀ i : Fin k, {j : ℕ // j ∈ balancedBlock k n i} → ℂ |
            ∀ j ∈ Finset.range n, z m ≠ decode y j} := by
        have h1 : {y | ∀ j ∈ Finset.range n, z m ≠ decode y j} =
            ⋂ j ∈ Finset.range n, {y | z m ≠ decode y j} := by
          ext y; simp
        rw [h1]
        refine MeasurableSet.biInter (Set.to_countable _) fun j hj ↦ ?_
        have hjU := range_subset_iUnion_balancedBlock hk n hj
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hjU
        have hdec_j : (fun y ↦ decode y j) = fun y ↦ y i ⟨j, hi⟩ := by
          ext y; exact hdecode_eval y i j hi
        change MeasurableSet {y | z m ≠ (fun y ↦ decode y j) y}
        rw [hdec_j]
        have hm_j : Measurable (fun y : ∀ i : Fin k, {j : ℕ // j ∈ balancedBlock k n i} → ℂ ↦
            y i ⟨j, hi⟩) :=
          (measurable_pi_apply (⟨j, hi⟩ : {j : ℕ // j ∈ balancedBlock k n i})).comp
            (measurable_pi_apply i)
        have hset : {y : ∀ i : Fin k, {j : ℕ // j ∈ balancedBlock k n i} → ℂ |
            z m ≠ y i ⟨j, hi⟩} = ((fun y ↦ y i ⟨j, hi⟩) ⁻¹' {z m})ᶜ := by
          ext y; simp [eq_comm]
        rw [hset]
        exact ((measurableSet_singleton (z m)).preimage hm_j).compl
      have hm2 : MeasurableSet
          {y | ‖ratDerivRatio (fun j (_ : Unit) ↦ decode y j) k n () (z m)‖ ≤ 1} := by
        have hdec_meas : ∀ j ∈ Finset.range n, Measurable (fun y ↦ decode y j) := by
          intro j hj
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (range_subset_iUnion_balancedBlock hk n hj)
          have hdec_j : (fun y ↦ decode y j) = fun y ↦ y i ⟨j, hi⟩ := by
            ext y; exact hdecode_eval y i j hi
          rw [hdec_j]
          exact (measurable_pi_apply _).comp (measurable_pi_apply i)
        have hevalP : Measurable
            (fun y ↦ (randPoly (fun j (_ : Unit) ↦ decode y j) n ()).eval (z m)) := by
          have heq : (fun y ↦ (randPoly (fun j (_ : Unit) ↦ decode y j) n ()).eval (z m)) =
              fun y ↦ ∏ j ∈ Finset.range n, (z m - decode y j) := by
            ext y; exact eval_randPoly _ n () (z m)
          rw [heq]
          exact Finset.measurable_prod _ fun j hj ↦ measurable_const.sub (hdec_meas j hj)
        have hevalQ : Measurable
            (fun y ↦ (iteratedDerivPoly (fun j (_ : Unit) ↦ decode y j) k n ()).eval (z m)) := by
          have heq : (fun y ↦
              (iteratedDerivPoly (fun j (_ : Unit) ↦ decode y j) k n ()).eval (z m)) =
              fun y ↦ (k.factorial : ℂ) *
                ∑ t ∈ (Finset.range n).powersetCard k,
                  ∏ j ∈ (Finset.range n) \ t, (z m - decode y j) := by
            ext y
            rw [iteratedDerivPoly_eq_factorial_mul_sum, Polynomial.eval_mul, Polynomial.eval_C,
              ← Polynomial.coe_evalRingHom, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Polynomial.coe_evalRingHom, Polynomial.eval_prod]
            simp
          rw [heq]
          refine measurable_const.mul (Finset.measurable_sum _ fun t _ ↦ ?_)
          exact Finset.measurable_prod _ fun j hj ↦
            measurable_const.sub (hdec_meas j (Finset.sdiff_subset hj))
        have hrat_meas : Measurable
            (fun y ↦ ‖ratDerivRatio (fun j (_ : Unit) ↦ decode y j) k n () (z m)‖) := by
          simp_rw [ratDerivRatio_def]
          exact (hevalQ.div (measurable_const.mul hevalP)).norm
        exact measurableSet_le hrat_meas measurable_const
      exact hm1.inter hm2
    have hpre_E : {ω | ∀ m : Fin L, IsSmallOrPole Z k n ω (z m)} =
        {ω | (fun i ↦ Y i ω) ∈ E} := by
      ext ω
      simp only [Set.mem_ofPred_eq, E]
      refine forall_congr' fun m ↦ ?_
      refine isSmallOrPole_congr_range Z (fun j (_ : Unit) ↦ decode (fun i ↦ Y i ω) j)
        k n ω () (z m) fun j hj ↦ ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (range_subset_iUnion_balancedBlock hk n hj)
      rw [hdecode_eval (fun i ↦ Y i ω) i j hi]
    have hdec := ctv_decoupling hY_meas hY_indep hE_meas
    rw [hpre_E]
    let E_dec : Set (Ω × Ω) :=
      {q : Ω × Ω | ∀ (m : Fin L) (α : Finset (Fin k)),
        IsSmallOrPole (fun j (_ : Unit) ↦ hybridSample k n (fun j ↦ Z j q.1) (fun j ↦ Z j q.2) α j)
          k n () (z m)}
    have hdec_sub : {q : Ω × Ω | ∀ α : Finset (Fin k),
        decoupledTuple (fun i ↦ Y i q.1) (fun i ↦ Y i q.2) α ∈ E} ⊆ E_dec := by
      intro q hq m α
      refine (isSmallOrPole_congr_range
        (fun j (_ : Unit) ↦ decode (decoupledTuple (fun i ↦ Y i q.1) (fun i ↦ Y i q.2) α) j)
        (fun j (_ : Unit) ↦ hybridSample k n (fun j ↦ Z j q.1) (fun j ↦ Z j q.2) α j)
        k n () () (z m) fun j hj ↦ ?_).mp (hq α m)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (range_subset_iUnion_balancedBlock hk n hj)
      rw [hdecode_eval (decoupledTuple (fun i ↦ Y i q.1) (fun i ↦ Y i q.2) α) i j hi]
      by_cases hiα : i ∈ α
      · have hmem : ∃ i' ∈ α, j ∈ balancedBlock k n i' := ⟨i, hiα, hi⟩
        rw [decoupledTuple_apply_of_mem _ _ hiα]
        simp [hybridSample, hmem, Y]
      · have hnot : ¬ ∃ i' ∈ α, j ∈ balancedBlock k n i' := by
          rintro ⟨i', hi'α, hi'⟩
          have heq_i : i' = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (balancedBlock_pairwiseDisjoint k n
              (Set.mem_univ i') (Set.mem_univ i) hne) hi' hi
          exact hiα (heq_i ▸ hi'α)
        rw [decoupledTuple_apply_of_notMem _ _ hiα]
        simp [hybridSample, hnot, Y]
    let B_evt : Fin k × InjMap → Set (Ω × Ω) := fun p ↦
      {q : Ω × Ω | ∀ r : Fin d,
        ‖∑ j ∈ balancedBlock k n p.1,
          ((z (p.2.1 r) - Z j q.1)⁻¹ - (z (p.2.1 r) - Z j q.2)⁻¹)‖ ≤ 2}
    have hB_meas : ∀ p : Fin k × InjMap, MeasurableSet (B_evt p) := by
      intro p
      have heq : B_evt p = ⋂ r : Fin d,
          {q : Ω × Ω | ‖∑ j ∈ balancedBlock k n p.1,
            ((z (p.2.1 r) - Z j q.1)⁻¹ - (z (p.2.1 r) - Z j q.2)⁻¹)‖ ≤ 2} := by
        ext q; simp [B_evt]
      rw [heq]
      refine MeasurableSet.iInter fun r ↦ ?_
      have hm : Measurable (fun q : Ω × Ω ↦
          ‖∑ j ∈ balancedBlock k n p.1,
            ((z (p.2.1 r) - Z j q.1)⁻¹ - (z (p.2.1 r) - Z j q.2)⁻¹)‖) :=
        (Finset.measurable_sum _ fun j _ ↦
          ((measurable_const.sub ((hZ_meas j).comp measurable_fst)).inv).sub
            ((measurable_const.sub ((hZ_meas j).comp measurable_snd)).inv)).norm
      exact measurableSet_le hm measurable_const
    have hE_dec_sub : E_dec ⊆ ⋃ p ∈ (Finset.univ : Finset (Fin k × InjMap)), B_evt p := by
      intro q hq
      obtain ⟨ℓ, I, hI_card, hI_le⟩ := cor_decouple_consequence hk n
        (fun j ↦ Z j q.1) (fun j ↦ Z j q.2) z hq
      have hd_le_I : d ≤ I.card := by
        change L ≤ k * I.card at hI_card
        rw [hL_eq, mul_comm] at hI_card
        exact Nat.le_of_mul_le_mul_left hI_card hk
      obtain ⟨I', hI'_sub, hI'_card⟩ := Finset.exists_subset_card_eq hd_le_I
      let eI : Fin d ≃ I' := (I'.equivFin.trans (finCongr hI'_card)).symm
      let ι : InjMap := ⟨fun r ↦ (eI r).1, fun r₁ r₂ heq ↦ eI.injective (Subtype.ext heq)⟩
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, B_evt, Set.mem_ofPred_eq]
      exact ⟨(ℓ, ι), fun r ↦ hI_le (eI r).1 (hI'_sub (eI r).2)⟩
    have hP2_union : P2.real E_dec ≤ ∑ p ∈ (Finset.univ : Finset (Fin k × InjMap)),
        P2.real (B_evt p) := by
      have h1 : P2 E_dec ≤ ∑ p ∈ (Finset.univ : Finset (Fin k × InjMap)), P2 (B_evt p) :=
        le_trans (measure_mono hE_dec_sub) (measure_biUnion_finset_le Finset.univ B_evt)
      have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun p _ ↦ measure_ne_top P2 _) h1
      rwa [ENNReal.toReal_sum fun p _ ↦ measure_ne_top P2 _] at h2
    have hP2_piece : ∀ p : Fin k × InjMap,
        P2.real (B_evt p) ≤ C_of p.2 / ((n : ℝ) / (2 * k)) ^ (2 ^ (k + 1) : ℕ) := by
      intro p
      let B := balancedBlock k n p.1
      let eB : Fin B.card ≃ B := B.equivFin.symm
      let idx : ℕ → ℕ := fun m ↦ if hm : m < B.card then (eB ⟨m, hm⟩).1 else n + m
      have hidx_inj : Function.Injective idx := by
        intro m₁ m₂ heq
        dsimp only [idx] at heq
        split_ifs at heq with h₁ h₂ h₂
        · have hsub : (eB ⟨m₁, h₁⟩ : ℕ) = (eB ⟨m₂, h₂⟩ : ℕ) := heq
          have hfin : (⟨m₁, h₁⟩ : Fin B.card) = ⟨m₂, h₂⟩ := eB.injective (Subtype.ext hsub)
          exact Fin.mk.inj hfin
        · have hlt : (eB ⟨m₁, h₁⟩).1 < n :=
            Finset.mem_range.mp (balancedBlock_subset k n p.1 (eB ⟨m₁, h₁⟩).2)
          omega
        · have hlt : (eB ⟨m₂, h₂⟩).1 < n :=
            Finset.mem_range.mp (balancedBlock_subset k n p.1 (eB ⟨m₂, h₂⟩).2)
          omega
        · omega
      let Y_idx : ℕ → Ω × Ω → (Fin d → ℂ) := fun m ↦ X_full p.2.1 (idx m)
      have hY_idx_meas : ∀ m, Measurable (Y_idx m) := fun m ↦ hX_meas p.2.1 (idx m)
      have hY_idx_indep : iIndepFun Y_idx P2 := (hX_indep p.2.1).precomp hidx_inj
      have hY_idx_ident : ∀ m, IdentDistrib (Y_idx m) (X_full p.2.1 0) P2 P2 :=
        fun m ↦ hX_ident p.2.1 (idx m)
      have hB_eq : B_evt p =
          {q : Ω × Ω | ∀ r : Fin d, ‖∑ m ∈ Finset.range B.card, Y_idx m q r‖ ≤ 2} := by
        ext q
        simp only [B_evt, Set.mem_ofPred_eq]
        refine forall_congr' fun r ↦ ?_
        have hsum_eq : (∑ j ∈ B, ((z (p.2.1 r) - Z j q.1)⁻¹ - (z (p.2.1 r) - Z j q.2)⁻¹)) =
            ∑ m ∈ Finset.range B.card, Y_idx m q r := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine (Finset.sum_bij (fun (m : Fin B.card) _ ↦ (eB m).1)
            (fun m _ ↦ (eB m).2)
            (fun m₁ _ m₂ _ h ↦ eB.injective (Subtype.ext h))
            (fun j hj ↦ ⟨eB.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
            (fun m _ ↦ by simp [Y_idx, idx, m.2, X_full])).symm
        rw [hsum_eq]
      rw [hB_eq, (prod_real_sum_eq_of_iid (hX_meas p.2.1) hY_idx_meas (hX_indep p.2.1)
        hY_idx_indep (hX_ident p.2.1) hY_idx_ident B.card 2).symm]
      have hB_card_ge_nk : n / k ≤ B.card := card_balancedBlock_ge hk n p.1
      have hB_card_pos : 1 ≤ B.card := by
        have h2 : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
        omega
      have hB_card_ge_real : (n : ℝ) / (2 * k) ≤ (B.card : ℝ) := by
        have h2 : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
        have hdiv_lt : n < (n / k + 1) * k := by linarith [Nat.lt_mul_div_succ n hk]
        have hn_le_2 : n ≤ 2 * (n / k) * k := by nlinarith
        have h_real : (n : ℝ) ≤ (2 * k : ℝ) * (B.card : ℝ) := by
          have : n ≤ 2 * k * B.card := by nlinarith
          exact_mod_cast this
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hd_div : ((d : ℝ) / 2) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
        dsimp only [d]
        rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by norm_num)]
      refine (hC_bound p.2 B.card hB_card_pos).trans ?_
      rw [hd_div, Real.rpow_natCast]
      refine div_le_div_of_nonneg_left (hC_pos p.2).le (by positivity) ?_
      exact pow_le_pow_left₀ (by positivity) hB_card_ge_real _
    have hP2_tot : P2.real E_dec ≤ C₀ / ((n : ℝ) / (2 * k)) ^ (2 ^ (k + 1) : ℕ) := by
      calc
        P2.real E_dec ≤ ∑ p ∈ (Finset.univ : Finset (Fin k × InjMap)), P2.real (B_evt p) :=
          hP2_union
        _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin k × InjMap)),
            C_of p.2 / ((n : ℝ) / (2 * k)) ^ (2 ^ (k + 1) : ℕ) :=
          Finset.sum_le_sum fun p _ ↦ hP2_piece p
        _ = (∑ p ∈ (Finset.univ : Finset (Fin k × InjMap)), C_of p.2) /
            ((n : ℝ) / (2 * k)) ^ (2 ^ (k + 1) : ℕ) :=
          (Finset.sum_div _ _ _).symm
        _ ≤ C₀ / ((n : ℝ) / (2 * k)) ^ (2 ^ (k + 1) : ℕ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hsum_eq : (∑ p ∈ (Finset.univ : Finset (Fin k × InjMap)), C_of p.2) =
              (k : ℝ) * ∑ ι : InjMap, C_of ι := by
            rw [Fintype.sum_prod_type]
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hsum_eq]
          dsimp only [C₀]
          have h1 : (1 : ℝ) ≤ (Fintype.card InjMap : ℝ) + 1 := by
            linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card InjMap)]
          have h2 : ∑ ι : InjMap, C_of ι ≤ 1 + ∑ ι : InjMap, C_of ι := by linarith
          have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hsum_nonneg : 0 ≤ ∑ ι : InjMap, C_of ι := Finset.sum_nonneg fun ι _ ↦ (hC_pos ι).le
          nlinarith
    have hrpow_le :
        (P2.real {q : Ω × Ω | ∀ α : Finset (Fin k),
          decoupledTuple (fun i ↦ Y i q.1) (fun i ↦ Y i q.2) α ∈ E}) ^ ((2 ^ k : ℝ)⁻¹) ≤
        C_big / (n : ℝ) ^ 2 := by
      have h1 : P2.real {q : Ω × Ω | ∀ α : Finset (Fin k),
          decoupledTuple (fun i ↦ Y i q.1) (fun i ↦ Y i q.2) α ∈ E} ≤
          C₀ / ((n : ℝ) / (2 * k)) ^ (2 ^ (k + 1) : ℕ) :=
        le_trans (measureReal_mono hdec_sub) hP2_tot
      have h2 := Real.rpow_le_rpow measureReal_nonneg h1
        (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 ^ k : ℝ)))
      refine h2.trans ?_
      have hbase_pos : 0 < (n : ℝ) / (2 * k) := by positivity
      rw [Real.div_rpow hC₀_pos.le (by positivity), ← Real.rpow_natCast ((n : ℝ) / (2 * k)),
        ← Real.rpow_mul hbase_pos.le]
      have hexp : ((2 ^ (k + 1) : ℕ) : ℝ) * ((2 ^ k : ℝ)⁻¹) = 2 := by
        push_cast
        rw [pow_succ', mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      rw [hexp, Real.rpow_two, div_pow, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    exact le_trans hdec hrpow_le

end Papers.arxiv_2307_06788

