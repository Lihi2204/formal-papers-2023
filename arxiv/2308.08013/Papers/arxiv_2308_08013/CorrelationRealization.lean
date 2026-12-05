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

import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Papers.arxiv_2308_08013.BlockConcatenation

/-!
# Unconditional Correlation Realization and Refutation of the Polynomial Sarnak Conjecture

This module combines the Hahn–Katznelson sparse block-concatenation subshift construction of
`Papers.arxiv_2308_08013.BlockConcatenation` with the sign-alignment correlation estimates of
`Papers.arxiv_2308_08013.Sharpness` to complete the unconditional correlation-realization results
and refutation of Eisner's Polynomial Sarnak Conjecture in Ronnie Pavlov, *Minimal zero entropy
subshifts can be unrestricted along any sparse set*
(`psarnakv4.tex`):

1. **Abstract $\mathbb{Z}$-Indexed Sequence Realization**: for every finite discrete nonempty
   alphabet $A$ and every injective sequence $s : \mathbb{N} \to \mathbb{N}$ whose range has upper
   Banach density $0$, there exists a minimal zero-topological-entropy two-sided subshift
   $X \subseteq A^{\mathbb{Z}}$ realizing every two-sided sequence $u : \mathbb{Z} \to A$ along
   $n \mapsto s(n)$.
2. **Unconditional End-to-End Correlation Realization over $\mathrm{Fin}\,3$**: for every
   eventually injective sequence $p : \mathbb{N} \to \mathbb{N}$ with
   $d_{\mathbb{N}}^*(\mathrm{range}\,p) = 0$, there exists a single minimal zero-entropy subshift
   $X \subseteq (\mathrm{Fin}\,3)^{\mathbb{Z}}$ that simultaneously realizes the Cesàro correlation
   asymptotics of arbitrary integer weights $\rho : \mathbb{N} \to \mathbb{Z}$, yielding positive
   `EReal`-valued and real-valued `Filter.limsup` corollaries without auxiliary boundedness
   hypotheses.
3. **Binary $\{0, 1\}$ (`Fin 2`) Sign Observable and Packaged Dynamical Realization**: encoding
   signs via $f(x) = 2 x(0) - 1$ on `Subshift (Fin 2) ℤ` realizes exact positive real
   `Filter.limsup` $\alpha > 0$ along any eventually strictly increasing sequence
   $p : \mathbb{N} \to \mathbb{N}$ of zero upper Banach density, both on `Subshift (Fin 2) ℤ` and
   as a packaged compact metric topological dynamical system.
4. **Unconditional Möbius $6 / \pi^2$ Correlation and Refutation of the Polynomial Sarnak
   Conjecture**: specializing $\rho = \mu$ along any eventually injective sequence of zero upper
   Banach density — and in particular along every polynomial $P \in \mathbb{N}[X]$ with
   $\deg P \ge 2$ — produces a minimal zero-entropy subshift attaining Möbius correlation limit
   $6 / \pi^2$, refuting `Dynamics.PolynomialSarnakConjecture` and its universe-polymorphic
   counterpart `Dynamics.PolynomialSarnakConjectureUniv`.
5. **Cesàro $|\rho|$ vs. Upper Natural Density Equivalence and Unbounded Support Counterexample**:
   establishes the unconditional implication from positive upper natural density of
   $\{n \in \mathbb{N} \mid \rho(n) \neq 0\}$ to positive Cesàro `limsup` of $|\rho|$, proves the
   sharp two-way equivalence for uniformly bounded $\rho : \mathbb{N} \to \mathbb{Z}$, and
   constructs an explicit unbounded dyadic-spike sequence $\rho : \mathbb{N} \to \mathbb{Z}$ whose
   Cesàro means are bounded above by $2$ with strictly positive real `limsup` while its support has
   zero upper Banach and upper natural density.

## Main declarations

- `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_unrestricted_seq_int`: realization of
  arbitrary $\mathbb{Z}$-indexed configurations along injective zero-Banach-density sequences.
- `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_correlation_of_injOn`,
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_pos_ereal_limsup_correlation`,
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_pos_real_limsup_correlation`:
  unconditional correlation realization on minimal zero-entropy subshifts over `Fin 3`.
- `Papers.arxiv_2308_08013.instUniformSpaceFin`: scoped discrete uniformity $\bot$ on `Fin n`.
- `Papers.arxiv_2308_08013.finTwoSignVal`, `Papers.arxiv_2308_08013.intPosIndicatorFinTwo`,
  `Papers.arxiv_2308_08013.mul_finTwoSignVal_intPosIndicatorFinTwo`,
  `Papers.arxiv_2308_08013.subshiftBinarySignContinuousMap`,
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_finTwo_limsup_eq_of_strictMonoOn`,
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_tds_limsup_eq_of_strictMonoOn`: binary
  observable $f(x) = 2 x(0) - 1$ on `Subshift (Fin 2) ℤ` and packaged topological dynamical system
  realization of positive Cesàro `limsup`.
- `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_moebius_six_div_pi_sq`,
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_moebius_poly_six_div_pi_sq`,
  `Papers.arxiv_2308_08013.not_polynomialSarnakConjecture`,
  `Papers.arxiv_2308_08013.not_polynomialSarnakConjectureUniv`: unconditional Möbius correlation
  limit $6 / \pi^2$ and refutation of Eisner's Polynomial Sarnak Conjecture across all universes.
- `Papers.arxiv_2308_08013.pos_ereal_limsup_abs_cesaro_of_pos_upperNaturalDensity`,
  `Papers.arxiv_2308_08013.pos_real_limsup_abs_cesaro_of_pos_upperNaturalDensity_of_bddAbove`,
  `Papers.arxiv_2308_08013.pos_limsup_abs_cesaro_iff_pos_upperNaturalDensity_of_bdd`,
  `Papers.arxiv_2308_08013.exists_int_seq_pos_bdd_limsup_and_upperBanachDensityNat_support_eq_zero`:
  relationship between positive Cesàro `limsup` of $|\rho|$ and positive upper natural density of
  the support of $\rho$, together with the dyadic-spike counterexample for unbounded $\rho$.

## Source correspondence

Corresponds to `psarnakv4.tex`:
- Abstract (lines 48–50):
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_unrestricted_seq_int`.
- Abstract (line 52) & Section 1 (Conjecture 2, lines 71–80, 127–131):
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_moebius_six_div_pi_sq`,
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_moebius_poly_six_div_pi_sq`,
  `Papers.arxiv_2308_08013.not_polynomialSarnakConjecture`,
  `Papers.arxiv_2308_08013.not_polynomialSarnakConjectureUniv`.
- Section 1 (lines 114–125):
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_correlation_of_injOn`,
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_pos_ereal_limsup_correlation`,
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_pos_real_limsup_correlation`,
  `Papers.arxiv_2308_08013.pos_ereal_limsup_abs_cesaro_of_pos_upperNaturalDensity`,
  `Papers.arxiv_2308_08013.pos_real_limsup_abs_cesaro_of_pos_upperNaturalDensity_of_bddAbove`,
  `Papers.arxiv_2308_08013.pos_limsup_abs_cesaro_iff_pos_upperNaturalDensity_of_bdd`,
  `Papers.arxiv_2308_08013.exists_int_seq_pos_bdd_limsup_and_upperBanachDensityNat_support_eq_zero`.
- Post-`\end{document}` draft Corollary (lines 249–268):
  `Papers.arxiv_2308_08013.finTwoSignVal`, `Papers.arxiv_2308_08013.intPosIndicatorFinTwo`,
  `Papers.arxiv_2308_08013.mul_finTwoSignVal_intPosIndicatorFinTwo`,
  `Papers.arxiv_2308_08013.subshiftBinarySignContinuousMap`,
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_subshift_finTwo_limsup_eq_of_strictMonoOn`,
  `Papers.arxiv_2308_08013.exists_minimal_zeroEntropy_tds_limsup_eq_of_strictMonoOn`.
-/

public section

open Filter Function Set SymbolicDynamics.FullShift
open scoped Finset Topology

namespace Papers.arxiv_2308_08013

/-- Scoped discrete uniformity $\bot$ on finite alphabets `Fin n` within
`Papers.arxiv_2308_08013`. -/
scoped instance instUniformSpaceFin (n : ℕ) : UniformSpace (Fin n) := ⊥

/-! ### 1. Abstract `ℤ`-Indexed Sequence Realization -/

section AbstractSeqInt

/-- For every finite discrete nonempty alphabet $A$ and every injective sequence
$s : \mathbb{N} \to \mathbb{N}$ whose range has upper Banach density $0$, there exists a two-sided
subshift $X \subseteq A^{\mathbb{Z}}$ that is minimal (both as a $\mathbb{Z}$-flow and as a forward
minimal subset), has zero ambient and intrinsic Bowen–Dinaburg topological entropy, and realizes
every two-sided sequence $u : \mathbb{Z} \to A$ along $n \mapsto s(n)$ via $x(s(n)) = u(n)$ for all
$n \in \mathbb{N}$. -/
theorem exists_minimal_zeroEntropy_subshift_unrestricted_seq_int {A : Type*} [UniformSpace A]
    [DiscreteUniformity A] [Finite A] [Nonempty A] {s : ℕ → ℕ} (hs_inj : Function.Injective s)
    (hs_dens : Dynamics.upperBanachDensityNat (Set.range s) = 0) :
    ∃ X : Subshift A ℤ,
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift A) (X : Set (ℤ → A)) = 0 ∧
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 ∧
      ∀ u : ℤ → A, ∃ x ∈ X, ∀ n : ℕ, x (s n : ℤ) = u (n : ℤ) := by
  obtain ⟨X, hmin₁, hmin₂, hent, hunr⟩ :=
    exists_minimal_zeroEntropy_subshift_unrestricted_seq (A := A) hs_inj hs_dens
  have hent_intr :
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 := by
    rw [Dynamics.coverEntropy_subshiftShiftHomeomorph, hent]
  refine ⟨X, hmin₁, hmin₂, hent, hent_intr, fun u ↦ ?_⟩
  exact hunr fun n ↦ u (n : ℤ)

end AbstractSeqInt

/-! ### 2. Unconditional End-to-End Correlation Realization on `Subshift (Fin 3) ℤ` -/

section EndToEndFinThreeCorrelation

/-- Any real sequence $b : \mathbb{N} \to \mathbb{R}$ whose real-valued `Filter.limsup` along
`atTop` is strictly positive is automatically bounded above on $\mathbb{N}$ (since an unbounded
sequence has empty eventual-upper-bound set in $\mathbb{R}$, where `Real.sInf_empty = 0`). -/
private lemma bddAbove_range_of_pos_limsup {b : ℕ → ℝ} (hpos : 0 < Filter.limsup b atTop) :
    BddAbove (Set.range b) := by
  have hne : {a : ℝ | ∀ᶠ N : ℕ in atTop, b N ≤ a}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [Filter.limsup_eq, hemp, Real.sInf_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨a₀, ha₀⟩ := hne
  rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at ha₀
  obtain ⟨N₀, hN₀⟩ := ha₀
  have hsub : Set.range b ⊆ b '' Set.Iio N₀ ∪ Set.Iic a₀ := by
    rintro _ ⟨N, rfl⟩
    rcases lt_or_ge N N₀ with hlt | hge
    · exact Or.inl ⟨N, hlt, rfl⟩
    · exact Or.inr (hN₀ N hge)
  exact (((Set.finite_Iio N₀).image b).bddAbove.union bddAbove_Iic).mono hsub

/-- **Unconditional End-to-End Sign-Alignment Correlation Realization**: for every eventually
injective sequence $p : \mathbb{N} \to \mathbb{N}$ whose range has upper Banach density $0$, there
exists a two-sided subshift $X \subseteq (\mathrm{Fin}\,3)^{\mathbb{Z}}$ that is minimal (both as a
$\mathbb{Z}$-flow and as a forward minimal subset), has zero ambient and intrinsic topological
entropy, and such that for every integer sequence $\rho : \mathbb{N} \to \mathbb{Z}$ there exists a
basepoint $x_0 \in X$ realizing eventual sign alignment, vanishing Cesàro difference, and equal
`EReal`-valued, convergent, and bounded real Cesàro `limsup` with $|\rho|$. -/
theorem exists_minimal_zeroEntropy_subshift_correlation_of_injOn {p : ℕ → ℕ}
    (hp_inj : ∃ M : ℕ, (Set.Ici M).InjOn p)
    (hp_dens : Dynamics.upperBanachDensityNat (Set.range p) = 0) :
    ∃ X : Subshift (Fin 3) ℤ,
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift (Fin 3)) (X : Set (ℤ → Fin 3)) = 0 ∧
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 ∧
      ∀ ρ : ℕ → ℤ, ∃ x₀ : X,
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
  obtain ⟨X, hmin₁, hmin₂, hent, hunr⟩ :=
    exists_minimal_zeroEntropy_subshift_unrestricted_on (A := Fin 3) hp_dens
  have hent_intr :
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 := by
    rw [Dynamics.coverEntropy_subshiftShiftHomeomorph, hent]
  exact ⟨X, hmin₁, hmin₂, hent, hent_intr,
    exists_point_correlation_diff_tendsto_zero_of_unrestricted hp_inj hunr⟩

/-- Unconditional positive `EReal`-valued `Filter.limsup` correlation realization on a minimal
zero-entropy subshift over `Fin 3` along any eventually injective sequence $p : \mathbb{N} \to
\mathbb{N}$ of zero upper Banach density, valid for arbitrary (possibly unbounded)
$\rho : \mathbb{N} \to \mathbb{Z}$. -/
theorem exists_minimal_zeroEntropy_subshift_pos_ereal_limsup_correlation {p : ℕ → ℕ}
    (hp_inj : ∃ M : ℕ, (Set.Ici M).InjOn p)
    (hp_dens : Dynamics.upperBanachDensityNat (Set.range p) = 0) {ρ : ℕ → ℤ}
    (hρ : (0 : EReal) < Filter.limsup (fun N : ℕ ↦
      (((∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ) : ℝ) : EReal)) atTop) :
    ∃ (X : Subshift (Fin 3) ℤ) (x₀ : X),
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift (Fin 3)) (X : Set (ℤ → Fin 3)) = 0 ∧
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 ∧
      (0 : EReal) < Filter.limsup (fun N : ℕ ↦
        (((∑ n ∈ Finset.Icc 1 N,
          (ρ n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ) : ℝ) : EReal))
          atTop := by
  obtain ⟨X, hmin₁, hmin₂, hent, hent_intr, hcorr⟩ :=
    exists_minimal_zeroEntropy_subshift_correlation_of_injOn hp_inj hp_dens
  obtain ⟨x₀, -, -, hsup_eq, -, -⟩ := hcorr ρ
  refine ⟨X, x₀, hmin₁, hmin₂, hent, hent_intr, ?_⟩
  rwa [hsup_eq]

/-- Unconditional positive real-valued `Filter.limsup` correlation realization on a minimal
zero-entropy subshift over `Fin 3` along any eventually injective sequence $p : \mathbb{N} \to
\mathbb{N}$ of zero upper Banach density, without any auxiliary `BddAbove` hypothesis. -/
theorem exists_minimal_zeroEntropy_subshift_pos_real_limsup_correlation {p : ℕ → ℕ}
    (hp_inj : ∃ M : ℕ, (Set.Ici M).InjOn p)
    (hp_dens : Dynamics.upperBanachDensityNat (Set.range p) = 0) {ρ : ℕ → ℤ}
    (hρ : 0 < Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop) :
    ∃ (X : Subshift (Fin 3) ℤ) (x₀ : X),
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift (Fin 3)) (X : Set (ℤ → Fin 3)) = 0 ∧
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 ∧
      Filter.limsup (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ρ n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ)) atTop =
        Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop ∧
      0 < Filter.limsup (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ρ n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ)) atTop := by
  obtain ⟨X, hmin₁, hmin₂, hent, hent_intr, hcorr⟩ :=
    exists_minimal_zeroEntropy_subshift_correlation_of_injOn hp_inj hp_dens
  obtain ⟨x₀, -, -, -, -, hreal⟩ := hcorr ρ
  have heq := hreal (bddAbove_range_of_pos_limsup hρ)
  exact ⟨X, x₀, hmin₁, hmin₂, hent, hent_intr, heq, heq.symm ▸ hρ⟩

end EndToEndFinThreeCorrelation

/-! ### 3. Binary `{0, 1}` (`Fin 2`) Observable & Packaged Dynamical Realization -/

section BinarySignRealization

/-- Real $\{-1, 1\}$ decoding $a \mapsto 2 a - 1$ on the binary alphabet `Fin 2`, sending `0 ↦ -1`
and `1 ↦ 1`. -/
@[expose] def finTwoSignVal (a : Fin 2) : ℝ :=
  2 * (a.1 : ℝ) - 1

/-- Definitional unfolding of `Papers.arxiv_2308_08013.finTwoSignVal`. -/
theorem finTwoSignVal_def (a : Fin 2) :
    finTwoSignVal a = 2 * (a.1 : ℝ) - 1 :=
  rfl

@[simp, grind =]
theorem finTwoSignVal_zero : finTwoSignVal 0 = -1 := by
  rw [finTwoSignVal_def]
  norm_num

@[simp, grind =]
theorem finTwoSignVal_one : finTwoSignVal 1 = 1 := by
  rw [finTwoSignVal_def]
  norm_num

/-- Binary positivity indicator of an integer $m \in \mathbb{Z}$ into `Fin 2`, sending strictly
positive integers to `1` and nonpositive integers to `0`. -/
@[expose] def intPosIndicatorFinTwo (m : ℤ) : Fin 2 :=
  if 0 < m then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2308_08013.intPosIndicatorFinTwo`. -/
theorem intPosIndicatorFinTwo_def (m : ℤ) :
    intPosIndicatorFinTwo m = if 0 < m then 1 else 0 :=
  rfl

/-- Multiplying any integer $m \in \mathbb{Z}$ (cast to $\mathbb{R}$) by
`finTwoSignVal (intPosIndicatorFinTwo m)` recovers $|(m : \mathbb{R})|$, including at $m = 0$. -/
@[simp, grind =]
theorem mul_finTwoSignVal_intPosIndicatorFinTwo (m : ℤ) :
    (m : ℝ) * finTwoSignVal (intPosIndicatorFinTwo m) = |(m : ℝ)| := by
  rw [intPosIndicatorFinTwo_def]
  split_ifs with hm
  · have hpos : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr hm
    rw [finTwoSignVal_one, mul_one, abs_of_pos hpos]
  · have hle : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr (not_lt.mp hm)
    rw [finTwoSignVal_zero, mul_neg_one, abs_of_nonpos hle]

/-- Continuous real-valued observable $f(x) = 2 x(0) - 1$ in $C(X, \mathbb{R})$ on a two-sided
binary subshift $X \subseteq (\mathrm{Fin}\,2)^{\mathbb{Z}}$. -/
@[expose] def subshiftBinarySignContinuousMap (X : Subshift (Fin 2) ℤ) : C(X, ℝ) :=
  ⟨fun x ↦ finTwoSignVal (x.1 0),
    (continuous_of_discreteTopology (f := finTwoSignVal)).comp
      ((continuous_apply (0 : ℤ)).comp continuous_subtype_val)⟩

/-- Definitional unfolding of `Papers.arxiv_2308_08013.subshiftBinarySignContinuousMap`. -/
theorem subshiftBinarySignContinuousMap_def (X : Subshift (Fin 2) ℤ) :
    ⇑(subshiftBinarySignContinuousMap X) = fun x : X ↦ finTwoSignVal (x.1 0) :=
  rfl

@[simp, grind =]
theorem subshiftBinarySignContinuousMap_apply (X : Subshift (Fin 2) ℤ) (x : X) :
    subshiftBinarySignContinuousMap X x = finTwoSignVal (x.1 0) :=
  rfl

/-- Evaluating `subshiftBinarySignContinuousMap X` along the $n$-th iterate of
`Dynamics.subshiftShiftHomeomorph X` reads coordinate $n \in \mathbb{Z}$ via `finTwoSignVal`. -/
@[grind =]
theorem subshiftBinarySignContinuousMap_zpow_apply (X : Subshift (Fin 2) ℤ) (n : ℤ) (x : X) :
    subshiftBinarySignContinuousMap X ((Dynamics.subshiftShiftHomeomorph X ^ n) x) =
      finTwoSignVal (x.1 n) := by
  rw [subshiftBinarySignContinuousMap_apply, Dynamics.subshiftShiftHomeomorph_zpow_apply,
    Subshift.coe_restrictShift, shift_apply, add_zero]

private lemma limsup_real_le_of_tendsto_sub_zero' {u v : ℕ → ℝ}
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

private lemma limsup_real_eq_of_tendsto_sub_zero_of_pos {a b : ℕ → ℝ}
    (hdiff : Tendsto (fun N : ℕ ↦ a N - b N) atTop (𝓝 0))
    (hb_nonneg : ∀ N : ℕ, 0 ≤ b N) (hb_pos : 0 < Filter.limsup b atTop) :
    Filter.limsup a atTop = Filter.limsup b atTop := by
  obtain ⟨C, hC⟩ := bddAbove_range_of_pos_limsup hb_pos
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
    Filter.isCoboundedUnder_le_of_le atTop hb_nonneg
  have ha_isBdd : IsBoundedUnder (· ≤ ·) atTop a :=
    ⟨C + 1, eventually_map.mpr (ha_bounds.mono fun _ h ↦ h.2)⟩
  have ha_isCobdd : IsCoboundedUnder (· ≤ ·) atTop a :=
    ⟨-1, fun c hc ↦ by
      rw [eventually_map] at hc
      obtain ⟨N, hNa, hNc⟩ := (ha_bounds.and hc).exists
      exact hNa.1.trans hNc⟩
  have hrev : Tendsto (fun N : ℕ ↦ b N - a N) atTop (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using hdiff.neg
  exact le_antisymm (limsup_real_le_of_tendsto_sub_zero' hdiff ha_isCobdd hb_isBdd)
    (limsup_real_le_of_tendsto_sub_zero' hrev hb_isCobdd ha_isBdd)

/-- **Binary Subshift Positive-`limsup` Correlation Realization**: for any eventually strictly
increasing sequence $p : \mathbb{N} \to \mathbb{N}$ whose range has upper Banach density $0$ and any
integer sequence $\mu : \mathbb{N} \to \mathbb{Z}$ with
$\limsup_{N \to \infty} \frac{1}{N} \sum_{n=1}^N |\mu(n)| = \alpha > 0$, there exist a minimal
zero-topological-entropy binary subshift $X \subseteq (\mathrm{Fin}\,2)^{\mathbb{Z}}$ and a point
$x_0 \in X$ whose Cesàro correlation with $f(x) = 2 x(0) - 1$ along $p$ has real `Filter.limsup`
equal to $\alpha$. -/
theorem exists_minimal_zeroEntropy_subshift_finTwo_limsup_eq_of_strictMonoOn {p : ℕ → ℕ}
    (hp_mono : ∃ M : ℕ, StrictMonoOn p (Set.Ici M))
    (hp_dens : Dynamics.upperBanachDensityNat (Set.range p) = 0) {μ : ℕ → ℤ} {α : ℝ}
    (hα_eq : Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(μ n : ℝ)|) / (N : ℝ)) atTop = α)
    (hα_pos : 0 < α) :
    ∃ (X : Subshift (Fin 2) ℤ) (x₀ : X),
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift (Fin 2)) (X : Set (ℤ → Fin 2)) = 0 ∧
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 ∧
      Filter.limsup (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (μ n : ℝ) * subshiftBinarySignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ)) atTop = α := by
  classical
  obtain ⟨M, hM⟩ := exists_injOn_Ici_of_exists_strictMonoOn_Ici hp_mono
  obtain ⟨X, hmin₁, hmin₂, hent, hunr⟩ :=
    exists_minimal_zeroEntropy_subshift_unrestricted_on (A := Fin 2) hp_dens
  have hent_intr :
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 := by
    rw [Dynamics.coverEntropy_subshiftShiftHomeomorph, hent]
  let u : ℕ → Fin 2 := fun s ↦
    if h : ∃ m : ℕ, M ≤ m ∧ p m = s then intPosIndicatorFinTwo (μ (Classical.choose h)) else 0
  obtain ⟨x, hxX, hxu⟩ := hunr u
  let x₀ : X := ⟨x, hxX⟩
  have halign : ∀ n : ℕ, M ≤ n →
      (μ n : ℝ) * subshiftBinarySignContinuousMap X
        ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀) = |(μ n : ℝ)| := by
    intro n hn
    have hex : ∃ m : ℕ, M ≤ m ∧ p m = p n := ⟨n, hn, rfl⟩
    have hspec := Classical.choose_spec hex
    have hm_eq : Classical.choose hex = n := hM hspec.1 hn hspec.2
    rw [subshiftBinarySignContinuousMap_zpow_apply]
    change (μ n : ℝ) * finTwoSignVal (x (p n : ℤ)) = _
    rw [hxu (p n) ⟨n, rfl⟩]
    dsimp only [u]
    rw [dite_eq_left hex, hm_eq, mul_finTwoSignVal_intPosIndicatorFinTwo]
  have hprefix : ∀ N : ℕ, M ≤ N →
      (∑ n ∈ Finset.Icc 1 N,
        ((μ n : ℝ) * subshiftBinarySignContinuousMap X
          ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀) - |(μ n : ℝ)|)) =
        ∑ n ∈ Finset.Ico 1 M,
          ((μ n : ℝ) * subshiftBinarySignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀) - |(μ n : ℝ)|) := by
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
    ((μ n : ℝ) * subshiftBinarySignContinuousMap X
      ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀) - |(μ n : ℝ)|)
  have hdiff : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N,
        (μ n : ℝ) * subshiftBinarySignContinuousMap X
          ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ) -
        (∑ n ∈ Finset.Icc 1 N, |(μ n : ℝ)|) / (N : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat constPrefix).congr' ?_
    refine (eventually_ge_atTop M).mono fun N hMN ↦ ?_
    dsimp only [constPrefix]
    rw [← sub_div, ← Finset.sum_sub_distrib, hprefix N hMN]
  have hb_pos :
      0 < Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(μ n : ℝ)|) / (N : ℝ)) atTop :=
    hα_eq.symm ▸ hα_pos
  have hsup_eq := limsup_real_eq_of_tendsto_sub_zero_of_pos hdiff
    (fun N ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg N)) hb_pos
  exact ⟨X, x₀, hmin₁, hmin₂, hent, hent_intr, hsup_eq.trans hα_eq⟩

/-- **Packaged Topological Dynamical System Realization**: for any eventually strictly increasing
sequence $p : \mathbb{N} \to \mathbb{N}$ whose range has upper Banach density $0$ and any integer
sequence $\mu : \mathbb{N} \to \mathbb{Z}$ with
$\limsup_{N \to \infty} \frac{1}{N} \sum_{n=1}^N |\mu(n)| = \alpha > 0$, there exist a compact
metric space $X$, a minimal zero-topological-entropy homeomorphism $T : X \simeq_t X$, a continuous
observable $f \in C(X, \mathbb{R})$, and a point $x_0 \in X$ such that
$\limsup_{N \to \infty} \frac{1}{N} \sum_{n=1}^N \mu(n) f(T^{p(n)} x_0) = \alpha$. -/
theorem exists_minimal_zeroEntropy_tds_limsup_eq_of_strictMonoOn {p : ℕ → ℕ}
    (hp_mono : ∃ M : ℕ, StrictMonoOn p (Set.Ici M))
    (hp_dens : Dynamics.upperBanachDensityNat (Set.range p) = 0) {μ : ℕ → ℤ} {α : ℝ}
    (hα_eq : Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(μ n : ℝ)|) / (N : ℝ)) atTop = α)
    (hα_pos : 0 < α) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (T : X ≃ₜ X) (f : C(X, ℝ)) (x₀ : X),
      T.IsMinimal ∧
      Dynamics.coverEntropy ⇑T Set.univ = 0 ∧
      Filter.limsup (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) * f ((T ^ (p n : ℤ)) x₀)) / (N : ℝ)) atTop = α := by
  obtain ⟨Y, x₀, hmin, -, -, hent_intr, hlimsup⟩ :=
    exists_minimal_zeroEntropy_subshift_finTwo_limsup_eq_of_strictMonoOn
      hp_mono hp_dens hα_eq hα_pos
  exact ⟨Y, Dynamics.subshiftMetricSpace Y, inferInstance, Dynamics.subshiftShiftHomeomorph Y,
    subshiftBinarySignContinuousMap Y, x₀, hmin, hent_intr, hlimsup⟩

end BinarySignRealization

/-! ### 4. Unconditional Möbius `6 / π²` & Refutation of the Polynomial Sarnak Conjecture -/

section MoebiusAndPolynomialSarnak

universe u

/-- For every eventually injective sequence $p : \mathbb{N} \to \mathbb{N}$ whose range has upper
Banach density $0$, there exist a minimal zero-topological-entropy subshift
$X \subseteq (\mathrm{Fin}\,3)^{\mathbb{Z}}$ and a point $x_0 \in X$ whose Möbius correlation with
`subshiftOriginSignContinuousMap X` along $p$ converges to $6 / \pi^2$, refuting
`Dynamics.SatisfiesSeqSarnakDisjointness` along $p$. -/
theorem exists_minimal_zeroEntropy_subshift_moebius_six_div_pi_sq {p : ℕ → ℕ}
    (hp_inj : ∃ M : ℕ, (Set.Ici M).InjOn p)
    (hp_dens : Dynamics.upperBanachDensityNat (Set.range p) = 0) :
    ∃ (X : Subshift (Fin 3) ℤ) (x₀ : X),
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift (Fin 3)) (X : Set (ℤ → Fin 3)) = 0 ∧
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 ∧
      Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ (p n : ℤ)) x₀)) / (N : ℝ))
        atTop (𝓝 (6 / Real.pi ^ 2)) ∧
      ¬ Dynamics.SatisfiesSeqSarnakDisjointness (Dynamics.subshiftShiftHomeomorph X) p := by
  obtain ⟨X, hmin₁, hmin₂, hent, hunr⟩ :=
    exists_minimal_zeroEntropy_subshift_unrestricted_on (A := Fin 3) hp_dens
  have hent_intr :
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 := by
    rw [Dynamics.coverEntropy_subshiftShiftHomeomorph, hent]
  obtain ⟨x₀, hsix⟩ := tendsto_moebius_correlation_six_div_pi_sq_of_unrestricted hp_inj hunr
  exact ⟨X, x₀, hmin₁, hmin₂, hent, hent_intr, hsix,
    not_satisfiesSeqSarnakDisjointness_of_unrestricted hp_inj hunr⟩

/-- For every polynomial $P \in \mathbb{N}[X]$ of degree at least $2$
(`(2 : WithBot ℕ) ≤ P.degree`), there exist a minimal zero-topological-entropy subshift
$X \subseteq (\mathrm{Fin}\,3)^{\mathbb{Z}}$ and a point $x_0 \in X$ whose Möbius correlation along
$n \mapsto P(n)$ converges to $6 / \pi^2$, refuting `Dynamics.SatisfiesSeqSarnakDisjointness` along
$n \mapsto P(n)$. -/
theorem exists_minimal_zeroEntropy_subshift_moebius_poly_six_div_pi_sq {P : Polynomial ℕ}
    (hdeg : (2 : WithBot ℕ) ≤ P.degree) :
    ∃ (X : Subshift (Fin 3) ℤ) (x₀ : X),
      (Dynamics.subshiftShiftHomeomorph X).IsMinimal ∧
      Dynamics.IsMinimalSubset (X.restrictShift 1) Set.univ ∧
      Dynamics.coverEntropy ⇑(Dynamics.twoSidedShift (Fin 3)) (X : Set (ℤ → Fin 3)) = 0 ∧
      @Dynamics.coverEntropy X (Dynamics.subshiftMetricSpace X).toUniformSpace
        ⇑(Dynamics.subshiftShiftHomeomorph X) Set.univ = 0 ∧
      Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius n : ℝ) * subshiftOriginSignContinuousMap X
            ((Dynamics.subshiftShiftHomeomorph X ^ ((P.eval n : ℕ) : ℤ)) x₀)) / (N : ℝ))
        atTop (𝓝 (6 / Real.pi ^ 2)) ∧
      ¬ Dynamics.SatisfiesSeqSarnakDisjointness (Dynamics.subshiftShiftHomeomorph X)
        (fun n ↦ P.eval n) := by
  have hp_inj : ∃ M : ℕ, (Set.Ici M).InjOn (fun n : ℕ ↦ P.eval n) :=
    ⟨0, ((Dynamics.strictMono_eval_of_two_le_degree hdeg).strictMonoOn _).injOn⟩
  have hp_dens : Dynamics.upperBanachDensityNat (Set.range fun n : ℕ ↦ P.eval n) = 0 :=
    Dynamics.upperBanachDensityNat_range_eval_eq_zero_of_two_le_degree hdeg
  exact exists_minimal_zeroEntropy_subshift_moebius_six_div_pi_sq hp_inj hp_dens

private lemma not_polynomialSarnakConjectureUniv_of_counterexample (Y : Type) [mY : MetricSpace Y]
    [CompactSpace Y] (T : Y ≃ₜ Y) (hmin : T.IsMinimal)
    (hent : Dynamics.coverEntropy ⇑T Set.univ = 0) (P : Polynomial ℕ)
    (hnot : ¬ Dynamics.SatisfiesSeqSarnakDisjointness T (fun n ↦ P.eval n)) :
    ¬ Dynamics.PolynomialSarnakConjectureUniv.{u} := by
  rw [Dynamics.polynomialSarnakConjectureUniv_iff]
  intro hconj
  let e : ULift.{u} Y ≃ₜ Y := Homeomorph.ulift
  let T_lift : ULift.{u} Y ≃ₜ ULift.{u} Y := e.trans (T.trans e.symm)
  have hsemi_up : Function.Semiconj e.symm T T_lift := fun x ↦ by
    simp [T_lift]
  have hsemi_down : Function.Semiconj e T_lift T := fun y ↦ by
    simp [T_lift]
  have hmin_lift : T_lift.IsMinimal :=
    hmin.of_surjective_semiconj e.symm.continuous e.symm.surjective hsemi_up
  have hent_lift : Dynamics.coverEntropy ⇑T_lift (Set.univ : Set (ULift.{u} Y)) = 0 := by
    have hcomap := Dynamics.coverEntropy_image_of_comap mY.toUniformSpace hsemi_down
      (Set.univ : Set (ULift.{u} Y))
    rw [Set.image_univ_of_surjective e.surjective, hent] at hcomap
    exact hcomap.symm
  have hdisj_lift := hconj (ULift.{u} Y) T_lift hmin_lift hent_lift P
  exact hnot
    ((Dynamics.satisfiesSeqSarnakDisjointness_iff_of_homeomorph_semiconj e hsemi_down).mp
      hdisj_lift)

/-- **Refutation of the Universe-Polymorphic Polynomial Sarnak Conjecture**: for every universe
level `u`, `Dynamics.PolynomialSarnakConjectureUniv.{u}` is false, witnessed by lifting the
minimal zero-entropy subshift counterexample for $P(X) = X^2$ to `ULift.{u} X`. -/
theorem not_polynomialSarnakConjectureUniv : ¬ Dynamics.PolynomialSarnakConjectureUniv.{u} := by
  let P : Polynomial ℕ := Polynomial.X ^ 2
  have hdeg : (2 : WithBot ℕ) ≤ P.degree := by
    rw [Polynomial.degree_X_pow]
    rfl
  obtain ⟨X, -, hmin, -, -, hent_intr, -, hnot_disj⟩ :=
    exists_minimal_zeroEntropy_subshift_moebius_poly_six_div_pi_sq hdeg
  exact @not_polynomialSarnakConjectureUniv_of_counterexample.{u} X
    (Dynamics.subshiftMetricSpace X) inferInstance (Dynamics.subshiftShiftHomeomorph X)
    hmin hent_intr P hnot_disj

/-- **Refutation of Eisner's Polynomial Sarnak Conjecture**: `Dynamics.PolynomialSarnakConjecture`
is unconditionally false. -/
theorem not_polynomialSarnakConjecture : ¬ Dynamics.PolynomialSarnakConjecture := by
  rw [Dynamics.polynomialSarnakConjecture_def]
  exact not_polynomialSarnakConjectureUniv.{0}

end MoebiusAndPolynomialSarnak

/-! ### 5. Cesàro `|ρ|` vs. Positive Upper Natural Density & Unbounded Support Counterexample -/

section SupportDensityEquivalence

private lemma prefixCardIcc_support_le_sum_abs (ρ : ℕ → ℤ) (N : ℕ) :
    (Dynamics.prefixCardIcc {n : ℕ | ρ n ≠ 0} N : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)| := by
  classical
  rw [Dynamics.prefixCardIcc_eq_card_filter]
  calc (((Finset.Icc 1 N).filter (· ∈ {n : ℕ | ρ n ≠ 0})).card : ℝ)
      = ∑ _n ∈ (Finset.Icc 1 N).filter (· ∈ {n : ℕ | ρ n ≠ 0}), (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ {n : ℕ | ρ n ≠ 0}), |(ρ n : ℝ)| := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hne : ρ n ≠ 0 := (Finset.mem_filter.mp hn).2
        have h1 : (1 : ℤ) ≤ |ρ n| := Int.one_le_abs hne
        exact_mod_cast h1
    _ ≤ ∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _

/-- Unconditional $(\Leftarrow)$ in `EReal`: if $\{n \in \mathbb{N} \mid \rho(n) \neq 0\}$ has
strictly positive upper natural density, then the `EReal`-valued Cesàro `Filter.limsup` of
$|\rho|$ is strictly positive. -/
theorem pos_ereal_limsup_abs_cesaro_of_pos_upperNaturalDensity {ρ : ℕ → ℤ}
    (hdens : 0 < Dynamics.upperNaturalDensity {n : ℕ | ρ n ≠ 0}) :
    (0 : EReal) < Filter.limsup (fun N : ℕ ↦
      (((∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ) : ℝ) : EReal)) atTop := by
  let A : Set ℕ := {n : ℕ | ρ n ≠ 0}
  have hhalf_pos : 0 < Dynamics.upperNaturalDensity A / 2 := half_pos hdens
  have hfreq : ∃ᶠ N : ℕ in atTop,
      Dynamics.upperNaturalDensity A / 2 < (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ) := by
    have hlt : Dynamics.upperNaturalDensity A / 2 <
        Filter.limsup (fun N : ℕ ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) atTop := by
      rw [← Dynamics.upperNaturalDensity_def]
      exact half_lt_self hdens
    exact Filter.frequently_lt_of_lt_limsup (Dynamics.isCoboundedUnder_prefixCardIcc_div A) hlt
  have hfreq_ereal : ∃ᶠ N : ℕ in atTop,
      ((Dynamics.upperNaturalDensity A / 2 : ℝ) : EReal) ≤
        (((∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ) : ℝ) : EReal) :=
    hfreq.mono fun N hN ↦ EReal.coe_le_coe_iff.mpr
      (hN.le.trans
        (div_le_div_of_nonneg_right (prefixCardIcc_support_le_sum_abs ρ N) (Nat.cast_nonneg N)))
  exact (EReal.coe_pos.mpr hhalf_pos).trans_le (Filter.le_limsup_of_frequently_le hfreq_ereal)

/-- Unconditional $(\Leftarrow)$ in $\mathbb{R}$ under bounded Cesàro means: if the Cesàro means of
$|\rho|$ are bounded above and $\{n \in \mathbb{N} \mid \rho(n) \neq 0\}$ has strictly positive
upper natural density, then the real-valued Cesàro `Filter.limsup` of $|\rho|$ is strictly
positive. -/
theorem pos_real_limsup_abs_cesaro_of_pos_upperNaturalDensity_of_bddAbove {ρ : ℕ → ℤ}
    (hbdd : BddAbove (Set.range fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)))
    (hdens : 0 < Dynamics.upperNaturalDensity {n : ℕ | ρ n ≠ 0}) :
    0 < Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop := by
  obtain ⟨C, hC⟩ := hbdd
  have hisBdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) :=
    Filter.isBoundedUnder_of ⟨C, fun N ↦ hC ⟨N, rfl⟩⟩
  have hle : Dynamics.upperNaturalDensity {n : ℕ | ρ n ≠ 0} ≤
      Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop := by
    rw [Dynamics.upperNaturalDensity_def]
    exact Filter.limsup_le_limsup
      (Eventually.of_forall fun N ↦
        div_le_div_of_nonneg_right (prefixCardIcc_support_le_sum_abs ρ N) (Nat.cast_nonneg N))
      (Dynamics.isCoboundedUnder_prefixCardIcc_div {n : ℕ | ρ n ≠ 0}) hisBdd
  exact hdens.trans_le hle

private lemma sum_abs_le_mul_prefixCardIcc_of_natAbs_le {ρ : ℕ → ℤ} {B : ℕ}
    (hB : ∀ n : ℕ, (ρ n).natAbs ≤ B) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) ≤
      (B : ℝ) * (Dynamics.prefixCardIcc {n : ℕ | ρ n ≠ 0} N : ℝ) := by
  classical
  have hfilter : (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) =
      ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ {n : ℕ | ρ n ≠ 0}), |(ρ n : ℝ)| := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hnNot ↦ ?_
    have hz : ρ n = 0 := by
      by_contra hne
      exact hnNot (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
    simp [hz]
  rw [hfilter, Dynamics.prefixCardIcc_eq_card_filter, mul_comm]
  calc (∑ n ∈ (Finset.Icc 1 N).filter (· ∈ {n : ℕ | ρ n ≠ 0}), |(ρ n : ℝ)|)
      ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (· ∈ {n : ℕ | ρ n ≠ 0}), (B : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have habs : |ρ n| ≤ (B : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact Int.ofNat_le.mpr (hB n)
        exact_mod_cast habs
    _ = (((Finset.Icc 1 N).filter (· ∈ {n : ℕ | ρ n ≠ 0})).card : ℝ) * (B : ℝ) := by
        simp [mul_comm]

/-- **Sharp Bounded-Weight Support-Density Equivalence**: for any uniformly bounded integer
sequence $\rho : \mathbb{N} \to \mathbb{Z}$, the real-valued Cesàro `Filter.limsup` of $|\rho|$ is
strictly positive if and only if $\{n \in \mathbb{N} \mid \rho(n) \neq 0\}$ has strictly positive
upper natural density. -/
theorem pos_limsup_abs_cesaro_iff_pos_upperNaturalDensity_of_bdd {ρ : ℕ → ℤ}
    (hbdd : ∃ B : ℕ, ∀ n : ℕ, (ρ n).natAbs ≤ B) :
    0 < Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop ↔
      0 < Dynamics.upperNaturalDensity {n : ℕ | ρ n ≠ 0} := by
  obtain ⟨B, hB⟩ := hbdd
  let A : Set ℕ := {n : ℕ | ρ n ≠ 0}
  have hpointwise : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ) ≤
        (B : ℝ) * ((Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) := fun N ↦ by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (sum_abs_le_mul_prefixCardIcc_of_natAbs_le hB N)
      (Nat.cast_nonneg N)
  have hrange_bdd :
      BddAbove (Set.range fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) := by
    refine ⟨(B : ℝ), ?_⟩
    rintro _ ⟨N, rfl⟩
    calc (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)
        ≤ (B : ℝ) * ((Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) := hpointwise N
      _ ≤ (B : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (Dynamics.prefixCardIcc_div_le_one A N) (Nat.cast_nonneg B)
      _ = (B : ℝ) := mul_one _
  refine ⟨fun hpos ↦ ?_,
    pos_real_limsup_abs_cesaro_of_pos_upperNaturalDensity_of_bddAbove hrange_bdd⟩
  by_contra hnot
  have hdens_zero : Dynamics.upperNaturalDensity A = 0 :=
    le_antisymm (not_lt.mp hnot) (Dynamics.upperNaturalDensity_nonneg A)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) :=
    Filter.isCoboundedUnder_le_of_le atTop fun N ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg N)
  have hsup_le_zero :
      Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hden_pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
    have hδ_pos : 0 < ε / ((B : ℝ) + 1) := div_pos hε hden_pos
    have hlt_ratio : ∀ᶠ N : ℕ in atTop,
        (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ) < ε / ((B : ℝ) + 1) := by
      have hlt_sup : Filter.limsup (fun N : ℕ ↦ (Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) atTop <
          ε / ((B : ℝ) + 1) := by
        rw [← Dynamics.upperNaturalDensity_def, hdens_zero]
        exact hδ_pos
      exact Filter.eventually_lt_of_limsup_lt hlt_sup (Dynamics.isBoundedUnder_prefixCardIcc_div A)
    have hle_ε : ∀ᶠ N : ℕ in atTop,
        (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ) ≤ ε := by
      refine hlt_ratio.mono fun N hN ↦ ?_
      calc (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)
          ≤ (B : ℝ) * ((Dynamics.prefixCardIcc A N : ℝ) / (N : ℝ)) := hpointwise N
        _ ≤ ((B : ℝ) + 1) * (ε / ((B : ℝ) + 1)) :=
            mul_le_mul (by linarith) hN.le (Dynamics.prefixCardIcc_div_nonneg A N) hden_pos.le
        _ = ε := mul_div_cancel₀ ε hden_pos.ne'
    exact Filter.limsup_le_of_le hcobdd hle_ε
  exact not_le_of_gt hpos hsup_le_zero

private lemma exists_two_pow_le_lt {N : ℕ} (hN : 1 ≤ N) :
    ∃ k : ℕ, 2 ^ k ≤ N ∧ N < 2 ^ (k + 1) := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨0, by decide, by decide⟩
  | succ m _ ih =>
    obtain ⟨k, hle, hlt⟩ := ih
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq
    · exact ⟨k, Nat.le_succ_of_le hle, hlt'⟩
    · have heq' : m + 1 = 2 ^ (k + 1) := heq
      refine ⟨k + 1, heq'.ge, ?_⟩
      rw [heq', pow_succ]
      have hpos : 0 < 2 ^ (k + 1) := by positivity
      omega

private lemma sum_range_two_pow_lt (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), ((2 ^ j : ℕ) : ℝ)) < ((2 ^ (k + 1) : ℕ) : ℝ) := by
  have hnat : (∑ j ∈ Finset.range (k + 1), 2 ^ j) + 1 = 2 ^ (k + 1) := by
    induction k with
    | zero => decide
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hlt : (∑ j ∈ Finset.range (k + 1), 2 ^ j) < 2 ^ (k + 1) := by omega
  exact_mod_cast hlt

/-- **Unbounded Dyadic-Spike Support-Density Counterexample**: there exists an unbounded integer
sequence $\rho : \mathbb{N} \to \mathbb{Z}$ (specifically $\rho(2^k) = 2^k$ and $0$ off powers of
$2$) whose Cesàro means $\frac{1}{N} \sum_{n=1}^N |\rho(n)|$ are bounded above on $\mathbb{N}$ and
have strictly positive real `Filter.limsup`, yet whose support $\{n \in \mathbb{N} \mid \rho(n) \neq
0\}$ has upper Banach density $0$ and upper natural density $0$. -/
theorem exists_int_seq_pos_bdd_limsup_and_upperBanachDensityNat_support_eq_zero :
    ∃ ρ : ℕ → ℤ,
      BddAbove (Set.range fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) ∧
      0 < Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop ∧
      Dynamics.upperBanachDensityNat {n : ℕ | ρ n ≠ 0} = 0 ∧
      Dynamics.upperNaturalDensity {n : ℕ | ρ n ≠ 0} = 0 := by
  classical
  let S : Set ℕ := Set.range fun k : ℕ ↦ 2 ^ k
  let ρ : ℕ → ℤ := fun n ↦ if n ∈ S then (n : ℤ) else 0
  have hmono_pow : StrictMono (fun j : ℕ ↦ 2 ^ j) :=
    fun a b hab ↦ Nat.pow_lt_pow_right one_lt_two hab
  have hcesaro_le_two : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ) ≤ 2 := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      obtain ⟨k, hk_le, hk_lt⟩ := exists_two_pow_le_lt hN1
      have hinj : Function.Injective (fun j : ℕ ↦ 2 ^ j) := hmono_pow.injective
      have hsub : (Finset.Icc 1 N).filter (· ∈ S) ⊆
          (Finset.range (k + 1)).image (fun j : ℕ ↦ (2 ^ j : ℕ)) := by
        intro n hn
        obtain ⟨hnIcc, j, rfl⟩ := Finset.mem_filter.mp hn
        have hj_le : 2 ^ j ≤ N := (Finset.mem_Icc.mp hnIcc).2
        have hj_lt_pow : 2 ^ j < 2 ^ (k + 1) := hj_le.trans_lt hk_lt
        have hj_lt : j < k + 1 :=
          (Nat.pow_lt_pow_iff_right one_lt_two).mp hj_lt_pow
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩
      have hsum_eq : (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) =
          ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ S), (n : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (· ∈ S)]
        have hzero : ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ n ∉ S), |(ρ n : ℝ)| = 0 := by
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          have hnS : n ∉ S := (Finset.mem_filter.mp hn).2
          simp [ρ, hnS]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnS : n ∈ S := (Finset.mem_filter.mp hn).2
        dsimp only [ρ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hnS h]
        exact_mod_cast abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)
      have hsum_le : (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) ≤ 2 * (N : ℝ) := by
        rw [hsum_eq]
        calc (∑ n ∈ (Finset.Icc 1 N).filter (· ∈ S), (n : ℝ))
            ≤ ∑ n ∈ (Finset.range (k + 1)).image (fun j : ℕ ↦ (2 ^ j : ℕ)), (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
          _ = ∑ j ∈ Finset.range (k + 1), ((2 ^ j : ℕ) : ℝ) :=
              Finset.sum_image (f := fun n : ℕ ↦ (n : ℝ)) (g := fun j : ℕ ↦ (2 ^ j : ℕ))
                fun _ _ _ _ h ↦ hinj h
          _ ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := (sum_range_two_pow_lt k).le
          _ = 2 * ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
          _ ≤ 2 * (N : ℝ) :=
              mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk_le) zero_le_two
      exact (div_le_iff₀ hN_pos).mpr hsum_le
  have hbdd : BddAbove (Set.range fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) :=
    ⟨2, by rintro _ ⟨N, rfl⟩; exact hcesaro_le_two N⟩
  have hpos_limsup :
      0 < Filter.limsup (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) atTop := by
    have hpow_ge_one : ∀ k : ℕ,
        1 ≤ (∑ n ∈ Finset.Icc 1 (2 ^ k), |(ρ n : ℝ)|) / ((2 ^ k : ℕ) : ℝ) := fun k ↦ by
      have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hcast_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr hpow_pos
      have hmem : 2 ^ k ∈ Finset.Icc 1 (2 ^ k) := Finset.mem_Icc.mpr ⟨hpow_pos, le_rfl⟩
      have hmemS : 2 ^ k ∈ S := ⟨k, rfl⟩
      have hval : |(ρ (2 ^ k) : ℝ)| = ((2 ^ k : ℕ) : ℝ) := by
        dsimp only [ρ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmemS h]
        exact_mod_cast abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ k))
      have hle_sum : ((2 ^ k : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 (2 ^ k), |(ρ n : ℝ)| := by
        rw [← hval]
        exact Finset.single_le_sum (f := fun n : ℕ ↦ |(ρ n : ℝ)|)
          (fun n _ ↦ abs_nonneg (ρ n : ℝ)) hmem
      exact (le_div_iff₀ hcast_pos).mpr (by linarith)
    have hfreq : ∃ᶠ N : ℕ in atTop,
        1 ≤ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ) := by
      rw [Filter.frequently_atTop]
      intro M
      refine ⟨2 ^ M, (Nat.lt_two_pow_self (n := M)).le, hpow_ge_one M⟩
    have hisBdd : IsBoundedUnder (· ≤ ·) atTop
        (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, |(ρ n : ℝ)|) / (N : ℝ)) :=
      Filter.isBoundedUnder_of ⟨2, hcesaro_le_two⟩
    exact zero_lt_one.trans_le (Filter.le_limsup_of_frequently_le hfreq hisBdd)
  have hsupp_eq : {n : ℕ | ρ n ≠ 0} = S := by
    ext n
    simp only [Set.mem_ofPred_eq, ρ]
    constructor
    · intro hne
      by_contra hnS
      simp [hnS] at hne
    · intro hnS
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hnS h]
      obtain ⟨k, rfl⟩ := hnS
      exact Int.natCast_ne_zero.mpr (by positivity)
  have hbd_zero : Dynamics.upperBanachDensityNat {n : ℕ | ρ n ≠ 0} = 0 := by
    rw [hsupp_eq]
    refine Dynamics.upperBanachDensityNat_range_eq_zero_of_tendsto_sub_atTop
      ⟨0, hmono_pow.strictMonoOn _⟩ ?_
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_id
    dsimp only [id_eq]
    have hk_le : k ≤ 2 ^ k := (Nat.lt_two_pow_self (n := k)).le
    have hpow_succ : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    omega
  have hund_zero : Dynamics.upperNaturalDensity {n : ℕ | ρ n ≠ 0} = 0 :=
    le_antisymm
      ((Dynamics.upperNaturalDensity_le_upperBanachDensityNat _).trans_eq hbd_zero)
      (Dynamics.upperNaturalDensity_nonneg _)
  exact ⟨ρ, hbdd, hpos_limsup, hbd_zero, hund_zero⟩

end SupportDensityEquivalence

end Papers.arxiv_2308_08013
