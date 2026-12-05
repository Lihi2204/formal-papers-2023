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

public import PaperLib.Dynamics.LatticeDensity.IntervalBanachDensity
public import PaperLib.Dynamics.TopologicalEntropy.SarnakDisjointness

/-!
# Banach-Density Sharpness, Sign-Alignment Correlation Realization, and Boundary Witnesses

This module formalizes three self-contained components of Ronnie Pavlov, *Minimal zero entropy
subshifts can be unrestricted along any sparse set*
(`psarnakv4.tex`):

1. **Sharpness of Zero Upper Banach Density**: any two-sided subshift $X \subseteq A^{\mathbb{Z}}$
   over a finite nonempty alphabet $A$ that realizes arbitrary coordinate assignments along a set
   $S \subseteq \mathbb{N}$ satisfies $p_X(n) \ge |A|^{|S \cap [k, k + n)|}$ for all $k, n \in
   \mathbb{N}$, hence $h_{\mathrm{top}}(\sigma, X) \ge d_{\mathbb{N}}^*(S) \log |A|$. When $A$ is
   nontrivial ($|A| \ge 2$) and $d_{\mathbb{N}}^*(S) > 0$, it follows that
   $h_{\mathrm{top}}(\sigma, X) > \frac{1}{2} d_{\mathbb{N}}^*(S) \log |A| > 0$, so $X$ cannot have
   zero topological entropy.
2. **Sign-Alignment Correlation Realization over $\mathrm{Fin}\,3$**: encoding signs in
   $\{-1, 0, 1\}$ via `finThreeSignVal` and `intSignFinThree` and evaluating the continuous origin
   observable `subshiftOriginSignContinuousMap X : C(X, ℝ)`, any subshift
   $X \subseteq (\mathrm{Fin}\,3)^{\mathbb{Z}}$ that is unrestricted along `Set.range p` for an
   eventually injective sequence $p : \mathbb{N} \to \mathbb{N}$ realizes exact pointwise equality
   $\rho(n) f(\sigma^{p(n)} x_0) = |\rho(n)|$ for all $n \ge M$ and arbitrary (possibly unbounded)
   $\rho : \mathbb{N} \to \mathbb{Z}$. Consequently, the Cesàro difference converges to $0$ via
   constant-prefix cancellation, preserving both `EReal`-valued and bounded real `limsup` as well as
   Cesàro limits; specializing to $\rho = \mu$ yields Cesàro limit $6 / \pi^2$ and refutes
   sequential Sarnak disjointness along $p$.
3. **Boundary Counterexamples**: counterexamples (under standard Lean axioms) establishing the
   necessity of degenerate boundary hypotheses ($A \neq \varnothing$, $|A| \ge 2$, injectivity of
   the enumerating sequence $s : \mathbb{N} \to \mathbb{N}$, and eventual injectivity of
   $p : \mathbb{N} \to \mathbb{N}$).

## Main declarations

- `Papers.arxiv_2308_08013.nat_card_pow_le_biComplexity_of_unrestricted`: combinatorial complexity
  lower bound $|A|^{|S \cap [k, k+n)|} \le p_X(n)$ for a subshift unrestricted along $S$.
- `Papers.arxiv_2308_08013.mul_log_card_le_coverEntropy_of_unrestricted`: sharp entropy lower bound
  $d_{\mathbb{N}}^*(S) \log |A| \le h_{\mathrm{top}}(\sigma, X)$.
- `Papers.arxiv_2308_08013.half_mul_log_card_lt_coverEntropy_of_pos_upperBanachDensityNat`,
  `Papers.arxiv_2308_08013.coverEntropy_ne_zero_of_pos_upperBanachDensityNat`: strict positivity
  $0 < \frac{1}{2} d_{\mathbb{N}}^*(S) \log |A| < h_{\mathrm{top}}(\sigma, X)$ and non-vanishing
  entropy when $|A| \ge 2$ and $d_{\mathbb{N}}^*(S) > 0$.
- `Papers.arxiv_2308_08013.finThreeSignVal`, `Papers.arxiv_2308_08013.intSignFinThree`,
  `Papers.arxiv_2308_08013.mul_finThreeSignVal_intSignFinThree`,
  `Papers.arxiv_2308_08013.subshiftOriginSignContinuousMap`: three-symbol sign encoding into
  $\{-1, 0, 1\}$ and continuous origin observable on `Subshift (Fin 3) ℤ`.
- `Papers.arxiv_2308_08013.exists_injOn_Ici_of_exists_strictMonoOn_Ici`: eventual strict
  monotonicity implies eventual injectivity on `Set.Ici M`.
- `Papers.arxiv_2308_08013.exists_point_sign_alignment_of_injOn_Ici`,
  `Papers.arxiv_2308_08013.exists_point_correlation_diff_tendsto_zero_of_unrestricted`,
  `Papers.arxiv_2308_08013.exists_point_correlation_limsup_eq_of_unrestricted`,
  `Papers.arxiv_2308_08013.exists_point_correlation_real_limsup_eq_of_unrestricted`,
  `Papers.arxiv_2308_08013.exists_point_correlation_tendsto_of_unrestricted`: constant-prefix
  cancellation and Cesàro `limsup` / limit realization for arbitrary $\rho : \mathbb{N} \to
  \mathbb{Z}$.
- `Papers.arxiv_2308_08013.tendsto_moebius_correlation_six_div_pi_sq_of_unrestricted`,
  `Papers.arxiv_2308_08013.not_satisfiesSeqSarnakDisjointness_of_unrestricted`: Möbius correlation
  limit $6 / \pi^2$ and refutation of `Dynamics.SatisfiesSeqSarnakDisjointness`.
- `Papers.arxiv_2308_08013.not_isMinimalSubset_subshift_of_isEmpty`,
  `Papers.arxiv_2308_08013.not_exists_minimal_subshift_of_isEmpty`,
  `Papers.arxiv_2308_08013.coverEntropy_subshift_ne_zero_of_isEmpty`,
  `Papers.arxiv_2308_08013.not_exists_zeroEntropy_subshift_of_isEmpty`,
  `Papers.arxiv_2308_08013.exists_subsingleton_minimal_zeroEntropy_unrestricted_univ`,
  `Papers.arxiv_2308_08013.not_exists_unrestricted_seq_of_not_injective`,
  `Papers.arxiv_2308_08013.exists_zeroBanachRange_posMean_forall_tds_tendsto_zero`: boundary
  counterexamples establishing the necessity of the corresponding hypotheses.

## Source correspondence

Corresponds to `psarnakv4.tex`:
- Section 1, sign-alignment correlation argument and Möbius $6 / \pi^2$ specialization (lines
  114–131) & uncommented post-`\end{document}` Corollary (lines 249–268):
  `Papers.arxiv_2308_08013.finThreeSignVal`, `Papers.arxiv_2308_08013.intSignFinThree`,
  `Papers.arxiv_2308_08013.mul_finThreeSignVal_intSignFinThree`,
  `Papers.arxiv_2308_08013.subshiftOriginSignContinuousMap`,
  `Papers.arxiv_2308_08013.exists_injOn_Ici_of_exists_strictMonoOn_Ici`,
  `Papers.arxiv_2308_08013.exists_point_sign_alignment_of_injOn_Ici`,
  `Papers.arxiv_2308_08013.exists_point_correlation_diff_tendsto_zero_of_unrestricted`,
  `Papers.arxiv_2308_08013.exists_point_correlation_limsup_eq_of_unrestricted`,
  `Papers.arxiv_2308_08013.exists_point_correlation_real_limsup_eq_of_unrestricted`,
  `Papers.arxiv_2308_08013.exists_point_correlation_tendsto_of_unrestricted`,
  `Papers.arxiv_2308_08013.tendsto_moebius_correlation_six_div_pi_sq_of_unrestricted`,
  `Papers.arxiv_2308_08013.not_satisfiesSeqSarnakDisjointness_of_unrestricted`.
- Section 3, Remark on sharpness of zero Banach density (lines 217–225):
  `Papers.arxiv_2308_08013.nat_card_pow_le_biComplexity_of_unrestricted`,
  `Papers.arxiv_2308_08013.mul_log_card_le_coverEntropy_of_unrestricted`,
  `Papers.arxiv_2308_08013.half_mul_log_card_lt_coverEntropy_of_pos_upperBanachDensityNat`,
  `Papers.arxiv_2308_08013.coverEntropy_ne_zero_of_pos_upperBanachDensityNat`.
- Boundary counterexamples for Theorem 5 (lines 109–112), Section 1 correlation
  remarks (lines 114–125), and Section 3 Remark (lines 217–225):
  `Papers.arxiv_2308_08013.not_isMinimalSubset_subshift_of_isEmpty`,
  `Papers.arxiv_2308_08013.not_exists_minimal_subshift_of_isEmpty`,
  `Papers.arxiv_2308_08013.coverEntropy_subshift_ne_zero_of_isEmpty`,
  `Papers.arxiv_2308_08013.not_exists_zeroEntropy_subshift_of_isEmpty`,
  `Papers.arxiv_2308_08013.exists_subsingleton_minimal_zeroEntropy_unrestricted_univ`,
  `Papers.arxiv_2308_08013.not_exists_unrestricted_seq_of_not_injective`,
  `Papers.arxiv_2308_08013.exists_zeroBanachRange_posMean_forall_tds_tendsto_zero`.
-/

@[expose] public section

open Filter Set SymbolicDynamics.FullShift
open scoped Finset Topology

namespace Papers.arxiv_2308_08013

/-! ### 1. Sharpness of Zero Upper Banach Density -/

section BanachDensitySharpness

/-- If a two-sided subshift $X \subseteq A^{\mathbb{Z}}$ over a finite nonempty alphabet $A$
realizes every assignment of symbols along $S \subseteq \mathbb{N}$, then for every starting point
$k \in \mathbb{N}$ and window length $n \in \mathbb{N}$, the factor complexity $p_X(n)$ is at least
$|A|^{|S \cap [k, k + n)|}$. -/
theorem nat_card_pow_le_biComplexity_of_unrestricted {A : Type*} [TopologicalSpace A] [Finite A]
    [Nonempty A] {S : Set ℕ} {X : Subshift A ℤ}
    (hu : ∀ u : ℕ → A, ∃ x ∈ X, ∀ s ∈ S, x (s : ℤ) = u s) (k n : ℕ) :
    Nat.card A ^ Dynamics.natIntervalCount S k n ≤ X.biComplexity n := by
  classical
  cases nonempty_fintype A
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let F : Finset ℕ := (Finset.Ico k (k + n)).filter (· ∈ S)
  let extendAssign : (F → A) → (ℕ → A) := fun v m ↦ if hm : m ∈ F then v ⟨m, hm⟩ else a₀
  choose xWitness hxMem hxEq using fun v : F → A ↦ hu (extendAssign v)
  let sliceMap : (F → A) → List A := fun v ↦ InfiniteWord.biSlice (xWitness v) (k : ℤ) n
  have hrange : Set.range sliceMap ⊆ X.biLanguageOfLength n := by
    rintro _ ⟨v, rfl⟩
    exact Subshift.mem_biLanguageOfLength_iff.mpr ⟨xWitness v, hxMem v, (k : ℤ), rfl⟩
  have hinj : Function.Injective sliceMap := by
    intro v₁ v₂ hslice
    funext ⟨m, hm⟩
    obtain ⟨hmIco, hmS⟩ := Finset.mem_filter.mp hm
    obtain ⟨hkm, hmk⟩ := Finset.mem_Ico.mp hmIco
    let j : ℕ := m - k
    have hjn : j < n := by omega
    have hjlen₁ : j < (sliceMap v₁).length := by
      dsimp only [sliceMap]
      rw [InfiniteWord.length_biSlice]
      exact hjn
    have hjlen₂ : j < (sliceMap v₂).length := by
      dsimp only [sliceMap]
      rw [InfiniteWord.length_biSlice]
      exact hjn
    have hget := congrArg (fun l : List A ↦ l[j]?) hslice
    rw [List.getElem?_eq_getElem hjlen₁, List.getElem?_eq_getElem hjlen₂] at hget
    have hval := Option.some.inj hget
    dsimp only [sliceMap] at hval
    rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice] at hval
    have hcast : (k : ℤ) + (j : ℤ) = (m : ℤ) := by omega
    rw [hcast, hxEq v₁ m hmS, hxEq v₂ m hmS] at hval
    dsimp only [extendAssign] at hval
    rwa [dite_eq_left hm, dite_eq_left hm] at hval
  have hcard_dom : Nat.card (F → A) = Nat.card A ^ Dynamics.natIntervalCount S k n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
      ← Nat.card_eq_fintype_card, Dynamics.natIntervalCount_def]
  rw [Subshift.biComplexity_def, ← hcard_dom, ← Set.ncard_range_of_injective hinj]
  exact Set.ncard_le_ncard hrange (X.biLanguageOfLength_finite n)

/-- For any finite nonempty discrete-uniformity alphabet $A$, subset $S \subseteq \mathbb{N}$, and
two-sided subshift $X \subseteq A^{\mathbb{Z}}$ realizing arbitrary symbol assignments along $S$,
the Bowen–Dinaburg topological entropy of the shift on $X$ is bounded below by
$d_{\mathbb{N}}^*(S) \log |A|$. -/
theorem mul_log_card_le_coverEntropy_of_unrestricted {A : Type*} [UniformSpace A]
    [DiscreteUniformity A] [Finite A] [Nonempty A] {S : Set ℕ} {X : Subshift A ℤ}
    (hu : ∀ u : ℕ → A, ∃ x ∈ X, ∀ s ∈ S, x (s : ℤ) = u s) :
    ((Dynamics.upperBanachDensityNat S * Real.log (Nat.card A : ℝ) : ℝ) : EReal) ≤
      Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift A) (X : Set (ℤ → A)) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨x₀, hx₀, -⟩ := hu (fun _ ↦ a₀)
  have hX_ne : (X : Set (ℤ → A)).Nonempty := ⟨x₀, hx₀⟩
  have himg := Dynamics.twoSidedShift_image_subshift X
  rw [Dynamics.coverEntropy_twoSidedShift_eq_sInf hX_ne himg, EReal.coe_le_coe_iff]
  refine le_csInf (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcard_one : 1 ≤ Nat.card A := Nat.card_pos
  have hlog_nonneg : 0 ≤ Real.log (Nat.card A : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr hcard_one)
  obtain ⟨k, hk⟩ := Dynamics.exists_natIntervalCount_ge_mul_upperBanachDensityNat (S := S) hn
  have hpow_le : ((Nat.card A : ℝ) ^ Dynamics.natIntervalCount S k n) ≤ (X.biComplexity n : ℝ) := by
    exact_mod_cast nat_card_pow_le_biComplexity_of_unrestricted hu k n
  have hpow_pos : (0 : ℝ) < (Nat.card A : ℝ) ^ Dynamics.natIntervalCount S k n := by
    positivity
  have hlog_le :
      (Dynamics.natIntervalCount S k n : ℝ) * Real.log (Nat.card A : ℝ) ≤
        Dynamics.twoSidedLogWordSeq (X : Set (ℤ → A)) n := by
    rw [Dynamics.twoSidedLogWordSeq_apply, Dynamics.ncard_twoSidedWordSet_subshift,
      ← Real.log_pow]
    exact Real.log_le_log hpow_pos hpow_le
  rw [le_div_iff₀ hn_pos]
  calc Dynamics.upperBanachDensityNat S * Real.log (Nat.card A : ℝ) * (n : ℝ)
      = (Dynamics.upperBanachDensityNat S * (n : ℝ)) * Real.log (Nat.card A : ℝ) := by ring
    _ ≤ (Dynamics.natIntervalCount S k n : ℝ) * Real.log (Nat.card A : ℝ) :=
        mul_le_mul_of_nonneg_right hk hlog_nonneg
    _ ≤ Dynamics.twoSidedLogWordSeq (X : Set (ℤ → A)) n := hlog_le

/-- If $A$ is a finite nontrivial discrete-uniformity alphabet ($|A| \ge 2$), $S \subseteq
\mathbb{N}$ has strictly positive upper Banach density $d_{\mathbb{N}}^*(S) > 0$, and the subshift
$X \subseteq A^{\mathbb{Z}}$ realizes arbitrary symbol assignments along $S$, then
$0 < \frac{1}{2} d_{\mathbb{N}}^*(S) \log |A| < h_{\mathrm{top}}(\sigma, X)$. -/
theorem half_mul_log_card_lt_coverEntropy_of_pos_upperBanachDensityNat {A : Type*} [UniformSpace A]
    [DiscreteUniformity A] [Finite A] [Nontrivial A] {S : Set ℕ}
    (hS : 0 < Dynamics.upperBanachDensityNat S) {X : Subshift A ℤ}
    (hu : ∀ u : ℕ → A, ∃ x ∈ X, ∀ s ∈ S, x (s : ℤ) = u s) :
    0 < ((Dynamics.upperBanachDensityNat S * Real.log (Nat.card A : ℝ) / 2 : ℝ) : EReal) ∧
      ((Dynamics.upperBanachDensityNat S * Real.log (Nat.card A : ℝ) / 2 : ℝ) : EReal) <
        Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift A) (X : Set (ℤ → A)) := by
  have hcard_gt : 1 < (Nat.card A : ℝ) := by exact_mod_cast Finite.one_lt_card (α := A)
  have hlog_pos : 0 < Real.log (Nat.card A : ℝ) := Real.log_pos hcard_gt
  have hprod_pos : 0 < Dynamics.upperBanachDensityNat S * Real.log (Nat.card A : ℝ) :=
    mul_pos hS hlog_pos
  have hhalf_pos : 0 < Dynamics.upperBanachDensityNat S * Real.log (Nat.card A : ℝ) / 2 :=
    half_pos hprod_pos
  have hhalf_lt :
      Dynamics.upperBanachDensityNat S * Real.log (Nat.card A : ℝ) / 2 <
        Dynamics.upperBanachDensityNat S * Real.log (Nat.card A : ℝ) :=
    half_lt_self hprod_pos
  refine ⟨EReal.coe_pos.mpr hhalf_pos, ?_⟩
  exact (EReal.coe_lt_coe_iff.mpr hhalf_lt).trans_le
    (mul_log_card_le_coverEntropy_of_unrestricted hu)

/-- Over a finite nontrivial discrete-uniformity alphabet $A$, no two-sided subshift
$X \subseteq A^{\mathbb{Z}}$ that is unrestricted along a set $S \subseteq \mathbb{N}$ of strictly
positive upper Banach density can have zero topological entropy. -/
theorem coverEntropy_ne_zero_of_pos_upperBanachDensityNat {A : Type*} [UniformSpace A]
    [DiscreteUniformity A] [Finite A] [Nontrivial A] {S : Set ℕ}
    (hS : 0 < Dynamics.upperBanachDensityNat S) {X : Subshift A ℤ}
    (hu : ∀ u : ℕ → A, ∃ x ∈ X, ∀ s ∈ S, x (s : ℤ) = u s) :
    Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift A) (X : Set (ℤ → A)) ≠ 0 := by
  obtain ⟨hpos, hlt⟩ := half_mul_log_card_lt_coverEntropy_of_pos_upperBanachDensityNat hS hu
  exact (hpos.trans hlt).ne'

end BanachDensitySharpness

/-! ### 2. Sign-Alignment Correlation Realization over `Fin 3` -/

section SignAlignmentCorrelation

/-- Real sign values in $\{-1, 0, 1\}$ assigned to the three-letter alphabet $\mathrm{Fin}\,3$:
`0 ↦ -1`, `1 ↦ 0`, and `2 ↦ 1`. -/
def finThreeSignVal : Fin 3 → ℝ
  | 0 => -1
  | 1 => 0
  | 2 => 1

/-- Definitional unfolding of `Papers.arxiv_2308_08013.finThreeSignVal`. -/
theorem finThreeSignVal_def (a : Fin 3) :
    finThreeSignVal a = match a with | 0 => -1 | 1 => 0 | 2 => 1 :=
  rfl

@[simp, grind =]
theorem finThreeSignVal_zero : finThreeSignVal 0 = -1 := rfl

@[simp, grind =]
theorem finThreeSignVal_one : finThreeSignVal 1 = 0 := rfl

@[simp, grind =]
theorem finThreeSignVal_two : finThreeSignVal 2 = 1 := rfl

/-- Three-symbol sign encoding of an integer $z \in \mathbb{Z}$ into $\mathrm{Fin}\,3$, sending
positive integers to `2`, negative integers to `0`, and $0$ to `1`. -/
def intSignFinThree (z : ℤ) : Fin 3 :=
  if 0 < z then 2 else if z < 0 then 0 else 1

/-- Definitional unfolding of `Papers.arxiv_2308_08013.intSignFinThree`. -/
theorem intSignFinThree_def (z : ℤ) :
    intSignFinThree z = if 0 < z then 2 else if z < 0 then 0 else 1 :=
  rfl

/-- Multiplying any integer $z$ (cast to $\mathbb{R}$) by the decoded sign of `intSignFinThree z`
recovers $|(z : \mathbb{R})|$. -/
@[simp, grind =]
theorem mul_finThreeSignVal_intSignFinThree (z : ℤ) :
    (z : ℝ) * finThreeSignVal (intSignFinThree z) = |(z : ℝ)| := by
  rw [intSignFinThree_def]
  split_ifs with hpos hneg
  · have hz : (0 : ℝ) < (z : ℝ) := Int.cast_pos.mpr hpos
    rw [finThreeSignVal_two, mul_one, abs_of_pos hz]
  · have hz : (z : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
    rw [finThreeSignVal_zero, mul_neg_one, abs_of_neg hz]
  · have hz0 : z = 0 := by omega
    subst hz0
    simp

/-- Continuous real-valued observable $f \in C(X, \mathbb{R})$ on a two-sided subshift
$X \subseteq (\mathrm{Fin}\,3)^{\mathbb{Z}}$ evaluating `finThreeSignVal` at coordinate $0$. -/
def subshiftOriginSignContinuousMap (X : Subshift (Fin 3) ℤ) : C(X, ℝ) :=
  ⟨fun x ↦ finThreeSignVal (x.1 0),
    (continuous_of_discreteTopology (f := finThreeSignVal)).comp
      ((continuous_apply (0 : ℤ)).comp continuous_subtype_val)⟩

/-- Definitional unfolding of `Papers.arxiv_2308_08013.subshiftOriginSignContinuousMap`. -/
theorem subshiftOriginSignContinuousMap_def (X : Subshift (Fin 3) ℤ) :
    ⇑(subshiftOriginSignContinuousMap X) = fun x : X ↦ finThreeSignVal (x.1 0) :=
  rfl

@[simp, grind =]
theorem subshiftOriginSignContinuousMap_apply (X : Subshift (Fin 3) ℤ) (x : X) :
    subshiftOriginSignContinuousMap X x = finThreeSignVal (x.1 0) :=
  rfl

/-- Every eventually strictly increasing sequence $p : \mathbb{N} \to \mathbb{N}$ on `Set.Ici M` is
eventually injective on `Set.Ici M`. -/
theorem exists_injOn_Ici_of_exists_strictMonoOn_Ici {p : ℕ → ℕ}
    (hp : ∃ M : ℕ, StrictMonoOn p (Set.Ici M)) :
    ∃ M : ℕ, (Set.Ici M).InjOn p := by
  obtain ⟨M, hM⟩ := hp
  exact ⟨M, hM.injOn⟩

private lemma limsup_ereal_coe_le_of_tendsto_sub_zero {a b : ℕ → ℝ}
    (hdiff : Tendsto (fun N : ℕ ↦ a N - b N) atTop (𝓝 0)) :
    Filter.limsup (fun N : ℕ ↦ (a N : EReal)) atTop ≤
      Filter.limsup (fun N : ℕ ↦ (b N : EReal)) atTop := by
  cases hL : Filter.limsup (fun N : ℕ ↦ (b N : EReal)) atTop using EReal.rec with
  | bot =>
    rw [le_bot_iff, EReal.eq_bot_iff_forall_lt]
    intro r
    have hlt_b : ∀ᶠ N : ℕ in atTop, (b N : EReal) < ((r - 2 : ℝ) : EReal) :=
      Filter.eventually_lt_of_limsup_lt (hL ▸ EReal.bot_lt_coe (r - 2))
    have hlt_d : ∀ᶠ N : ℕ in atTop, a N - b N < 1 :=
      hdiff.eventually (gt_mem_nhds zero_lt_one)
    have hle_a : ∀ᶠ N : ℕ in atTop, (a N : EReal) ≤ ((r - 1 : ℝ) : EReal) := by
      refine (hlt_b.and hlt_d).mono fun N ⟨hbN, hdN⟩ ↦ ?_
      have hb_real : b N < r - 2 := EReal.coe_lt_coe_iff.mp hbN
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hsup_le : Filter.limsup (fun N : ℕ ↦ (a N : EReal)) atTop ≤ ((r - 1 : ℝ) : EReal) :=
      Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ hle_a
    exact hsup_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  | coe r =>
    have hall : ∀ ε : ℝ, 0 < ε →
        Filter.limsup (fun N : ℕ ↦ (a N : EReal)) atTop ≤ ((r + 2 * ε : ℝ) : EReal) := by
      intro ε hε
      have hlt_b : ∀ᶠ N : ℕ in atTop, (b N : EReal) < ((r + ε : ℝ) : EReal) :=
        Filter.eventually_lt_of_limsup_lt
          (hL ▸ EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r hε))
      have hlt_d : ∀ᶠ N : ℕ in atTop, a N - b N < ε :=
        hdiff.eventually (gt_mem_nhds hε)
      have hle_a : ∀ᶠ N : ℕ in atTop, (a N : EReal) ≤ ((r + 2 * ε : ℝ) : EReal) := by
        refine (hlt_b.and hlt_d).mono fun N ⟨hbN, hdN⟩ ↦ ?_
        have hb_real : b N < r + ε := EReal.coe_lt_coe_iff.mp hbN
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      exact Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ hle_a
    cases hK : Filter.limsup (fun N : ℕ ↦ (a N : EReal)) atTop using EReal.rec with
    | bot => exact bot_le
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      by_contra hnot
      push Not at hnot
      have hle := hall ((s - r) / 4) (by linarith)
      rw [hK, EReal.coe_le_coe_iff] at hle
      linarith
    | top =>
      have htop := hall 1 zero_lt_one
      rw [hK] at htop
      exact absurd htop (not_le_of_gt (EReal.coe_lt_top _))
  | top => exact le_top

private lemma limsup_ereal_coe_eq_of_tendsto_sub_zero {a b : ℕ → ℝ}
    (hdiff : Tendsto (fun N : ℕ ↦ a N - b N) atTop (𝓝 0)) :
    Filter.limsup (fun N : ℕ ↦ (a N : EReal)) atTop =
      Filter.limsup (fun N : ℕ ↦ (b N : EReal)) atTop := by
  refine le_antisymm (limsup_ereal_coe_le_of_tendsto_sub_zero hdiff) ?_
  have hrev : Tendsto (fun N : ℕ ↦ b N - a N) atTop (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using hdiff.neg
  exact limsup_ereal_coe_le_of_tendsto_sub_zero hrev

private lemma limsup_real_le_of_tendsto_sub_zero {u v : ℕ → ℝ}
    (hdiff : Tendsto (fun N : ℕ ↦ u N - v N) atTop (𝓝 0))
    (hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u)
    (hv_bdd : IsBoundedUnder (· ≤ ·) atTop v) :
    Filter.limsup u atTop ≤ Filter.limsup v atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt_v : ∀ᶠ N : ℕ in atTop, v N < Filter.limsup v atTop + ε / 2 :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε)) hv_bdd
  have hlt_d : ∀ᶠ N : ℕ in atTop, u N - v N < ε / 2 :=
    hdiff.eventually (gt_mem_nhds (half_pos hε))
  have hle_u : ∀ᶠ N : ℕ in atTop, u N ≤ Filter.limsup v atTop + ε :=
    (hlt_v.and hlt_d).mono fun N ⟨hvN, hdN⟩ ↦ by linarith
  exact Filter.limsup_le_of_le hu_cobdd hle_u

private lemma limsup_real_eq_of_tendsto_sub_zero {a b : ℕ → ℝ}
    (hdiff : Tendsto (fun N : ℕ ↦ a N - b N) atTop (𝓝 0))
    (hb_nonneg : ∀ N : ℕ, 0 ≤ b N) (hb_bdd : BddAbove (Set.range b)) :
    Filter.limsup a atTop = Filter.limsup b atTop := by
  obtain ⟨C, hC⟩ := hb_bdd
  have hb_le : ∀ N : ℕ, b N ≤ C := fun N ↦ hC ⟨N, rfl⟩
  have hd_lt : ∀ᶠ N : ℕ in atTop, |a N - b N| < 1 := by
    simpa only [Real.dist_0_eq_abs] using Metric.tendsto_nhds.mp hdiff 1 zero_lt_one
  have ha_bounds : ∀ᶠ N : ℕ in atTop, -1 ≤ a N ∧ a N ≤ C + 1 := by
    refine hd_lt.mono fun N hN ↦ ?_
    have habs := abs_lt.mp hN
    exact ⟨by linarith [hb_nonneg N], by linarith [hb_le N]⟩
  have hb_isBdd : IsBoundedUnder (· ≤ ·) atTop b :=
    ⟨C, eventually_map.mpr (Eventually.of_forall hb_le)⟩
  have hb_isCobdd : IsCoboundedUnder (· ≤ ·) atTop b :=
    ⟨0, fun c hc ↦ by
      rw [eventually_map] at hc
      obtain ⟨N, hNc⟩ := hc.exists
      exact (hb_nonneg N).trans hNc⟩
  have ha_isBdd : IsBoundedUnder (· ≤ ·) atTop a :=
    ⟨C + 1, eventually_map.mpr (ha_bounds.mono fun _ h ↦ h.2)⟩
  have ha_isCobdd : IsCoboundedUnder (· ≤ ·) atTop a :=
    ⟨-1, fun c hc ↦ by
      rw [eventually_map] at hc
      obtain ⟨N, hNa, hNc⟩ := (ha_bounds.and hc).exists
      exact hNa.1.trans hNc⟩
  have hrev : Tendsto (fun N : ℕ ↦ b N - a N) atTop (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using hdiff.neg
  exact le_antisymm (limsup_real_le_of_tendsto_sub_zero hdiff ha_isCobdd hb_isBdd)
    (limsup_real_le_of_tendsto_sub_zero hrev hb_isCobdd ha_isBdd)

/-- **Exact Tail Sign Alignment and Constant-Prefix Cancellation**: if a two-sided subshift
$X \subseteq (\mathrm{Fin}\,3)^{\mathbb{Z}}$ realizes arbitrary symbol assignments along
`Set.range p` and $p : \mathbb{N} \to \mathbb{N}$ is injective on `Set.Ici M`, then for any
integer-valued weight $\rho : \mathbb{N} \to \mathbb{Z}$ (bounded or unbounded) there exists a
point $x_0 \in X$ such that for $f := \text{subshiftOriginSignContinuousMap}\ X$:
1. $\rho(n) f(\sigma^{p(n)} x_0) = |\rho(n)|$ for every $n \ge M$;
2. for every $N \ge M$, $\sum_{n=1}^N (\rho(n) f(\sigma^{p(n)} x_0) - |\rho(n)|)$ equals the
   $N$-independent finite prefix sum over `Finset.Ico 1 M`;
3. the Cesàro difference $\frac{1}{N} \sum_{n=1}^N \rho(n) f(\sigma^{p(n)} x_0) -
   \frac{1}{N} \sum_{n=1}^N |\rho(n)|$ converges to $0$ as $N \to \infty$. -/
theorem exists_point_sign_alignment_of_injOn_Ici {X : Subshift (Fin 3) ℤ} {p : ℕ → ℕ} {M : ℕ}
    (hp : (Set.Ici M).InjOn p)
    (hu : ∀ u : ℕ → Fin 3, ∃ x ∈ X, ∀ s ∈ Set.range p, x (s : ℤ) = u s) (ρ : ℕ → ℤ) :
    ∃ x₀ : X,
      (∀ n : ℕ, M ≤ n →
        (ρ n : ℝ) * subshiftOriginSignContinuousMap X
          ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀) = |(ρ n : ℝ)|) ∧
      (∀ N : ℕ, M ≤ N →
        (∑ n ∈ Finset.Icc 1 N,
          ((ρ n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀) - |(ρ n : ℝ)|)) =
          ∑ n ∈ Finset.Ico 1 M,
            ((ρ n : ℝ) * subshiftOriginSignContinuousMap X
              ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀) - |(ρ n : ℝ)|)) ∧
      Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ρ n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ) -
          (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop (𝓝 0) := by
  classical
  let u : ℕ → Fin 3 := fun s ↦
    if h : ∃ m : ℕ, M ≤ m ∧ p m = s then intSignFinThree (ρ (Classical.choose h)) else 1
  obtain ⟨x, hxX, hxu⟩ := hu u
  let x₀ : X := ⟨x, hxX⟩
  have halign : ∀ n : ℕ, M ≤ n →
      (ρ n : ℝ) * subshiftOriginSignContinuousMap X
        ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀) = |(ρ n : ℝ)| := by
    intro n hn
    have hex : ∃ m : ℕ, M ≤ m ∧ p m = p n := ⟨n, hn, rfl⟩
    have hspec := Classical.choose_spec hex
    have hm_eq : Classical.choose hex = n := hp hspec.1 hn hspec.2
    have hobs : subshiftOriginSignContinuousMap X
        ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀) =
        finThreeSignVal (intSignFinThree (ρ n)) := by
      rw [subshiftOriginSignContinuousMap_apply, Dynamics.subshiftShiftHomeomorph_zpow_apply,
        Subshift.coe_restrictShift, shift_apply, add_zero]
      change finThreeSignVal (x (p n : ℤ)) = _
      rw [hxu (p n) ⟨n, rfl⟩]
      dsimp only [u]
      rw [dite_eq_left hex, hm_eq]
    rw [hobs, mul_finThreeSignVal_intSignFinThree]
  have hprefix : ∀ N : ℕ, M ≤ N →
      (∑ n ∈ Finset.Icc 1 N,
        ((ρ n : ℝ) * subshiftOriginSignContinuousMap X
          ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀) - |(ρ n : ℝ)|)) =
        ∑ n ∈ Finset.Ico 1 M,
          ((ρ n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀) - |(ρ n : ℝ)|) := by
    intro N hMN
    symm
    refine Finset.sum_subset (fun n hn ↦ ?_) (fun n hnIcc hnNotIco ↦ ?_)
    · obtain ⟨hn1, hnM⟩ := Finset.mem_Ico.mp hn
      exact Finset.mem_Icc.mpr ⟨hn1, hnM.le.trans hMN⟩
    · obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hnIcc
      have hMn : M ≤ n := by
        by_contra hlt
        exact hnNotIco (Finset.mem_Ico.mpr ⟨hn1, Nat.lt_of_not_ge hlt⟩)
      exact sub_eq_zero.mpr (halign n hMn)
  let constPrefix : ℝ := ∑ n ∈ Finset.Ico 1 M,
    ((ρ n : ℝ) * subshiftOriginSignContinuousMap X
      ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀) - |(ρ n : ℝ)|)
  have htend : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N,
        (ρ n : ℝ) * subshiftOriginSignContinuousMap X
          ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ) -
        (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat constPrefix).congr' ?_
    refine (eventually_ge_atTop M).mono fun N hMN ↦ ?_
    dsimp only [constPrefix]
    rw [← sub_div, ← Finset.sum_sub_distrib, hprefix N hMN]
  exact ⟨x₀, halign, hprefix, htend⟩

/-- **General Correlation Realization on Unrestricted Subshifts over $\mathrm{Fin}\,3$**: for any
subshift $X \subseteq (\mathrm{Fin}\,3)^{\mathbb{Z}}$, eventually injective sequence
$p : \mathbb{N} \to \mathbb{N}$ such that $X$ realizes all $\mathrm{Fin}\,3$-assignments on
`Set.range p`, and arbitrary integer sequence $\rho : \mathbb{N} \to \mathbb{Z}$, there exists
$x_0 \in X$ such that for $f := \text{subshiftOriginSignContinuousMap}\ X$:
1. $\rho(n) f(\sigma^{p(n)} x_0) = |\rho(n)|$ eventually for $n \in \mathbb{N}$;
2. the Cesàro difference with $\frac{1}{N} \sum_{n=1}^N |\rho(n)|$ tends to $0$;
3. the `EReal`-valued `Filter.limsup` of the Cesàro correlation equals that of
   $\frac{1}{N} \sum_{n=1}^N |\rho(n)|$;
4. every real Cesàro limit $\alpha$ of $\frac{1}{N} \sum_{n=1}^N |\rho(n)|$ transfers to the
   Cesàro correlation;
5. whenever the Cesàro means of $|\rho|$ are bounded above in $\mathbb{R}$, the real-valued
   `Filter.limsup` of the Cesàro correlation equals that of $\frac{1}{N} \sum_{n=1}^N |\rho(n)|$. -/
theorem exists_point_correlation_diff_tendsto_zero_of_unrestricted {X : Subshift (Fin 3) ℤ}
    {p : ℕ → ℕ} (hp : ∃ M : ℕ, (Set.Ici M).InjOn p)
    (hu : ∀ u : ℕ → Fin 3, ∃ x ∈ X, ∀ s ∈ Set.range p, x (s : ℤ) = u s) (ρ : ℕ → ℤ) :
    ∃ x₀ : X,
      (∀ᶠ n : ℕ in atTop,
        (ρ n : ℝ) * subshiftOriginSignContinuousMap X
          ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀) = |(ρ n : ℝ)|) ∧
      Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ρ n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ) -
          (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop (𝓝 0) ∧
      Filter.limsup (fun N : ℕ ↦
        (((∑ n ∈ Finset.Icc 1 N,
          (ρ n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ) : ℝ) : EReal))
          atTop =
        Filter.limsup (fun N : ℕ ↦
          (((∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ) : ℝ) : EReal)) atTop ∧
      (∀ α : ℝ,
        Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop (𝓝 α) →
        Tendsto (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N,
            (ρ n : ℝ) * subshiftOriginSignContinuousMap X
              ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ)) atTop (𝓝 α)) ∧
      (BddAbove (Set.range fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) →
        Filter.limsup (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N,
            (ρ n : ℝ) * subshiftOriginSignContinuousMap X
              ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ)) atTop =
          Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop) := by
  obtain ⟨M, hM⟩ := hp
  obtain ⟨x₀, halign, -, hdiff⟩ := exists_point_sign_alignment_of_injOn_Ici hM hu ρ
  refine ⟨x₀, (eventually_ge_atTop M).mono halign, hdiff,
    limsup_ereal_coe_eq_of_tendsto_sub_zero hdiff, ?_, ?_⟩
  · intro α hα
    have hadd := hdiff.add hα
    rw [zero_add] at hadd
    exact hadd.congr fun N ↦ sub_add_cancel _ _
  · intro hbdd
    exact limsup_real_eq_of_tendsto_sub_zero hdiff
      (fun N ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg N)) hbdd

/-- Focused `EReal`-valued `Filter.limsup` realization on an unrestricted subshift over
$\mathrm{Fin}\,3$ for arbitrary $\rho : \mathbb{N} \to \mathbb{Z}$. -/
theorem exists_point_correlation_limsup_eq_of_unrestricted {X : Subshift (Fin 3) ℤ} {p : ℕ → ℕ}
    (hp : ∃ M : ℕ, (Set.Ici M).InjOn p)
    (hu : ∀ u : ℕ → Fin 3, ∃ x ∈ X, ∀ s ∈ Set.range p, x (s : ℤ) = u s) (ρ : ℕ → ℤ) :
    ∃ x₀ : X,
      Filter.limsup (fun N : ℕ ↦
        (((∑ n ∈ Finset.Icc 1 N,
          (ρ n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ) : ℝ) : EReal))
          atTop =
        Filter.limsup (fun N : ℕ ↦
          (((∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ) : ℝ) : EReal)) atTop := by
  obtain ⟨x₀, -, -, hsup, -, -⟩ :=
    exists_point_correlation_diff_tendsto_zero_of_unrestricted hp hu ρ
  exact ⟨x₀, hsup⟩

/-- Focused real-valued `Filter.limsup` realization on an unrestricted subshift over
$\mathrm{Fin}\,3$ when the Cesàro means of $|\rho|$ are bounded above. -/
theorem exists_point_correlation_real_limsup_eq_of_unrestricted {X : Subshift (Fin 3) ℤ}
    {p : ℕ → ℕ} (hp : ∃ M : ℕ, (Set.Ici M).InjOn p)
    (hu : ∀ u : ℕ → Fin 3, ∃ x ∈ X, ∀ s ∈ Set.range p, x (s : ℤ) = u s) {ρ : ℕ → ℤ}
    (hbdd : BddAbove (Set.range fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ))) :
    ∃ x₀ : X,
      Filter.limsup (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ρ n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ)) atTop =
        Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop := by
  obtain ⟨x₀, -, -, -, -, hreal⟩ :=
    exists_point_correlation_diff_tendsto_zero_of_unrestricted hp hu ρ
  exact ⟨x₀, hreal hbdd⟩

/-- Focused Cesàro-limit realization on an unrestricted subshift over $\mathrm{Fin}\,3$ whenever
$\frac{1}{N} \sum_{n=1}^N |\rho(n)| \to \alpha$. -/
theorem exists_point_correlation_tendsto_of_unrestricted {X : Subshift (Fin 3) ℤ} {p : ℕ → ℕ}
    (hp : ∃ M : ℕ, (Set.Ici M).InjOn p)
    (hu : ∀ u : ℕ → Fin 3, ∃ x ∈ X, ∀ s ∈ Set.range p, x (s : ℤ) = u s) {ρ : ℕ → ℤ} {α : ℝ}
    (hα : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop (𝓝 α)) :
    ∃ x₀ : X,
      Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ρ n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ)) atTop (𝓝 α) := by
  obtain ⟨x₀, -, -, -, hlim, -⟩ :=
    exists_point_correlation_diff_tendsto_zero_of_unrestricted hp hu ρ
  exact ⟨x₀, hlim α hα⟩

private lemma abs_moebius_cast_eq_sq (n : ℕ) :
    |(ArithmeticFunction.moebius n : ℝ)| = (ArithmeticFunction.moebius n : ℝ) ^ 2 := by
  have habs : |ArithmeticFunction.moebius n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  rw [abs_le] at habs
  have hcases : ArithmeticFunction.moebius n = -1 ∨ ArithmeticFunction.moebius n = 0 ∨
      ArithmeticFunction.moebius n = 1 := by omega
  rcases hcases with hm | hm | hm <;> simp [hm]

/-- **Möbius Correlation Realization Approaching $6 / \pi^2$**: if $X \subseteq
(\mathrm{Fin}\,3)^{\mathbb{Z}}$ is unrestricted along `Set.range p` for an eventually injective
sequence $p : \mathbb{N} \to \mathbb{N}$, there exists $x_0 \in X$ whose Möbius correlation with
`subshiftOriginSignContinuousMap X` along $p$ converges to $6 / \pi^2$. -/
theorem tendsto_moebius_correlation_six_div_pi_sq_of_unrestricted {X : Subshift (Fin 3) ℤ}
    {p : ℕ → ℕ} (hp : ∃ M : ℕ, (Set.Ici M).InjOn p)
    (hu : ∀ u : ℕ → Fin 3, ∃ x ∈ X, ∀ s ∈ Set.range p, x (s : ℤ) = u s) :
    ∃ x₀ : X,
      Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ))
        atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hmoeb_abs :
      Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N, |(ArithmeticFunction.moebius n : ℝ)|) / (N : ℝ))
        atTop (𝓝 (6 / Real.pi ^ 2)) := by
    refine ArithmeticFunction.tendsto_sum_moebius_sq_div.congr fun N ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ (abs_moebius_cast_eq_sq n).symm
  exact exists_point_correlation_tendsto_of_unrestricted hp hu hmoeb_abs

/-- Any two-sided subshift $X \subseteq (\mathrm{Fin}\,3)^{\mathbb{Z}}$ that is unrestricted along
`Set.range p` for an eventually injective sequence $p : \mathbb{N} \to \mathbb{N}$ violates
`Dynamics.SatisfiesSeqSarnakDisjointness` along $p$. -/
theorem not_satisfiesSeqSarnakDisjointness_of_unrestricted {X : Subshift (Fin 3) ℤ} {p : ℕ → ℕ}
    (hp : ∃ M : ℕ, (Set.Ici M).InjOn p)
    (hu : ∀ u : ℕ → Fin 3, ∃ x ∈ X, ∀ s ∈ Set.range p, x (s : ℤ) = u s) :
    ¬ Dynamics.SatisfiesSeqSarnakDisjointness (Dynamics.subshiftShiftHomeomorph X) p := by
  rw [Dynamics.satisfiesSeqSarnakDisjointness_iff_real]
  intro hdisj
  obtain ⟨x₀, hsix⟩ := tendsto_moebius_correlation_six_div_pi_sq_of_unrestricted hp hu
  have hzero := hdisj x₀ (subshiftOriginSignContinuousMap X)
  have heq : (6 / Real.pi ^ 2 : ℝ) = 0 := tendsto_nhds_unique hsix hzero
  have hpos : (0 : ℝ) < 6 / Real.pi ^ 2 := by positivity [Real.pi_pos]
  linarith

end SignAlignmentCorrelation

/-! ### 3. Boundary Counterexamples -/

section BoundaryCounterexamples

universe u

/-- Over an empty alphabet $A$, no subshift $X \subseteq A^{\mathbb{Z}}$ satisfies forward
minimality on `Set.univ` because $X$ is empty. -/
theorem not_isMinimalSubset_subshift_of_isEmpty {A : Type*} [TopologicalSpace A] [IsEmpty A]
    (X : Subshift A ℤ) :
    ¬ Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ := by
  intro hmin
  obtain ⟨x, -⟩ := hmin.nonempty
  exact isEmptyElim (x.1 0)

/-- Over an empty alphabet $A$, there exists no forward-minimal subshift
$X \subseteq A^{\mathbb{Z}}$. -/
theorem not_exists_minimal_subshift_of_isEmpty {A : Type*} [TopologicalSpace A] [IsEmpty A] :
    ¬ ∃ X : Subshift A ℤ, Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ := by
  rintro ⟨X, hX⟩
  exact not_isMinimalSubset_subshift_of_isEmpty X hX

/-- Over an empty alphabet $A$, every subshift $X \subseteq A^{\mathbb{Z}}$ has empty underlying
carrier and hence Bowen–Dinaburg entropy $\bot \neq 0$. -/
theorem coverEntropy_subshift_ne_zero_of_isEmpty {A : Type*} [UniformSpace A] [IsEmpty A]
    (X : Subshift A ℤ) :
    Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift A) (X : Set (ℤ → A)) ≠ 0 := by
  have hemp : (X : Set (ℤ → A)) = ∅ := Set.eq_empty_of_forall_notMem fun x _ ↦ isEmptyElim (x 0)
  rw [hemp, Dynamics.coverEntropy_empty]
  exact EReal.bot_ne_zero

/-- Over an empty alphabet $A$, there exists no subshift $X \subseteq A^{\mathbb{Z}}$ with zero
Bowen–Dinaburg topological entropy. -/
theorem not_exists_zeroEntropy_subshift_of_isEmpty {A : Type*} [UniformSpace A] [IsEmpty A] :
    ¬ ∃ X : Subshift A ℤ,
      Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift A) (X : Set (ℤ → A)) = 0 := by
  rintro ⟨X, hX⟩
  exact coverEntropy_subshift_ne_zero_of_isEmpty X hX

/-- **Singleton-Alphabet Counterexample**: over any nonempty subsingleton discrete-uniformity
alphabet $A$ ($|A| = 1$), `Set.univ : Set ℕ` has strictly positive upper Banach density ($= 1$), yet
the full shift $X = \top : \mathrm{Subshift}\,A\,\mathbb{Z}$ is minimal (both as a $\mathbb{Z}$-flow
and as a forward minimal subset), has zero topological entropy, and realizes every symbol assignment
along `Set.univ`. -/
theorem exists_subsingleton_minimal_zeroEntropy_unrestricted_univ {A : Type*} [UniformSpace A]
    [DiscreteUniformity A] [Subsingleton A] [Nonempty A] :
    0 < Dynamics.upperBanachDensityNat (Set.univ : Set ℕ) ∧
      ∃ X : Subshift A ℤ,
        (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
        Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
        Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift A) (X : Set (ℤ → A)) = 0 ∧
        ∀ u : ℕ → A, ∃ x ∈ X, ∀ s ∈ (Set.univ : Set ℕ), x (s : ℤ) = u s := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hbd_pos : 0 < Dynamics.upperBanachDensityNat (Set.univ : Set ℕ) := by
    rw [Dynamics.upperBanachDensityNat_univ]
    exact zero_lt_one
  let X : Subshift A ℤ := ⊤
  have hX_ne : Nonempty X := ⟨⟨fun _ ↦ a₀, Subshift.mem_top _⟩⟩
  have hX_sub : Subsingleton X :=
    ⟨fun x y ↦ Subtype.ext (funext fun k ↦ Subsingleton.elim (x.1 k) (y.1 k))⟩
  have hmin_flow : (Dynamics.subshiftShiftHomeomorph X).IsMinimal := by
    rw [Homeomorph.isMinimal_iff_forall_dense_orbit]
    intro y z
    exact subset_closure ⟨0, Subsingleton.elim _ z⟩
  have hmin_fwd : Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ := by
    rw [← Dynamics.subshiftShiftHomeomorph_def X,
      Dynamics.isMinimalSubset_univ_iff_nonempty_and_isMinimal (Dynamics.subshiftShiftHomeomorph X)]
    exact ⟨hX_ne, hmin_flow⟩
  have hent_zero : Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift A) (X : Set (ℤ → A)) = 0 := by
    let _ : Fintype A := Fintype.ofFinite A
    have hcard : Fintype.card A = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨a₀, fun b ↦ Subsingleton.elim b a₀⟩
    rw [Subshift.coe_top, Dynamics.coverEntropy_twoSidedShift_univ A, hcard, Nat.cast_one,
      ENNReal.log_one]
  have hunr : ∀ u : ℕ → A, ∃ x ∈ X, ∀ s ∈ (Set.univ : Set ℕ), x (s : ℤ) = u s := fun u ↦
    ⟨fun _ ↦ a₀, Subshift.mem_top _, fun s _ ↦ Subsingleton.elim _ (u s)⟩
  exact ⟨hbd_pos, X, hmin_flow, hmin_fwd, hent_zero, hunr⟩

/-- **Non-Injective Sequence Counterexample**: over any nontrivial alphabet $A$ ($|A| \ge 2$), if
$s : \mathbb{N} \to \mathbb{N}$ is not injective, no subshift $X \subseteq A^{\mathbb{Z}}$ can
satisfy $x(s_n) = u(n)$ for all $n \in \mathbb{N}$ for every $u : \mathbb{N} \to A$. -/
theorem not_exists_unrestricted_seq_of_not_injective {A : Type*} [TopologicalSpace A]
    [Nontrivial A] {s : ℕ → ℕ} (hs : ¬ Function.Injective s) :
    ¬ ∃ X : Subshift A ℤ, ∀ u : ℕ → A, ∃ x ∈ X, ∀ n : ℕ, x (s n : ℤ) = u n := by
  classical
  unfold Function.Injective at hs
  push Not at hs
  obtain ⟨n₁, n₂, hs_eq, hne⟩ := hs
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  rintro ⟨X, hX⟩
  obtain ⟨x, -, hx⟩ := hX (fun n ↦ if n = n₁ then a else b)
  have h₁ : x (s n₁ : ℤ) = a := by simpa [ite_eq_left (rfl : n₁ = n₁)] using hx n₁
  have h₂ : x (s n₂ : ℤ) = b := by simpa [ite_eq_right hne.symm] using hx n₂
  rw [hs_eq] at h₁
  exact hab (h₁.symm.trans h₂)

private lemma abs_sum_Icc_neg_one_pow_le_one (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n| ≤ 1 := by
  have hform : ∀ M : ℕ,
      (∑ n ∈ Finset.Icc 1 M, (-1 : ℝ) ^ n) = if Even M then 0 else -1 := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotMem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotMem, ih]
      by_cases hk : Even k
      · have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        rw [ite_eq_left hk, ite_eq_right hodd, pow_succ, hk.neg_one_pow]
        ring
      · have heven : Even (k + 1) := Nat.even_add_one.mpr hk
        have hk_odd : Odd k := Nat.not_even_iff_odd.mp hk
        rw [ite_eq_right hk, ite_eq_left heven, pow_succ, hk_odd.neg_one_pow]
        ring
  rw [hform N]
  split_ifs <;> norm_num

/-- **Non-Eventually-Injective Correlation Counterexample**: the constant time sequence
$p(n) = 0$ and alternating weight $\rho(n) = (-1)^n$ satisfy $d_{\mathbb{N}}^*(\mathrm{range}\,p) =
0$ and $\frac{1}{N} \sum_{n=1}^N |\rho(n)| \to 1$, yet for every topological space $X$,
homeomorphism $T : X \simeq_t X$, basepoint $x_0 \in X$, and continuous observable
$f \in C(X, \mathbb{R})$, the Cesàro correlation $\frac{1}{N} \sum_{n=1}^N \rho(n) f(T^{p(n)} x_0)$
converges to $0$. -/
theorem exists_zeroBanachRange_posMean_forall_tds_tendsto_zero :
    ∃ (p : ℕ → ℕ) (ρ : ℕ → ℤ),
      Dynamics.upperBanachDensityNat (Set.range p) = 0 ∧
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop (𝓝 1) ∧
      ∀ (X : Type u) [TopologicalSpace X] (T : X ≃ₜ X) (x₀ : X) (f : C(X, ℝ)),
        Tendsto (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N, (ρ n : ℝ) * f ((T ^ (p n : ℤ)) x₀)) / (N : ℝ))
          atTop (𝓝 0) := by
  refine ⟨fun _ ↦ 0, fun n ↦ (-1 : ℤ) ^ n, ?_, ?_, ?_⟩
  · have hfin : (Set.range fun _ : ℕ ↦ (0 : ℕ)).Finite := by
      rw [Set.range_const]
      exact Set.finite_singleton 0
    exact Dynamics.upperBanachDensityNat_of_finite hfin
  · have hev : (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(((-1 : ℤ) ^ n : ℤ) : ℝ)|) / (N : ℝ)) =ᶠ[atTop]
        fun _ : ℕ ↦ (1 : ℝ) := by
      refine (eventually_ge_atTop 1).mono fun N hN ↦ ?_
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hsum : (∑ n ∈ Finset.Icc 1 N, |(((-1 : ℤ) ^ n : ℤ) : ℝ)|) = (N : ℝ) := by
        have hterm : ∀ n : ℕ, |(((-1 : ℤ) ^ n : ℤ) : ℝ)| = 1 := fun n ↦ by
          push_cast
          rw [abs_pow, abs_neg, abs_one, one_pow]
        simp_rw [hterm]
        simp
      dsimp only
      rw [hsum, div_self hN_pos.ne']
    exact tendsto_const_nhds.congr' hev.symm
  · intro X _ T x₀ f
    refine squeeze_zero_norm (a := fun N : ℕ ↦ |f x₀| / (N : ℝ)) (fun N ↦ ?_)
      (tendsto_const_div_atTop_nhds_zero_nat |f x₀|)
    dsimp only
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    have hconst : (∑ n ∈ Finset.Icc 1 N, (((-1 : ℤ) ^ n : ℤ) : ℝ) * f ((T ^ ((0 : ℕ) : ℤ)) x₀)) =
        (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n) * f x₀ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hzpow : (T ^ ((0 : ℕ) : ℤ)) x₀ = x₀ := by simp
      rw [hzpow]
      push_cast
      rfl
    rw [hconst, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg (f x₀)) (abs_sum_Icc_neg_one_pow_le_one N)

end BoundaryCounterexamples

end Papers.arxiv_2308_08013
