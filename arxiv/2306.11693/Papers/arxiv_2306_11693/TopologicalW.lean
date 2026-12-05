module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Drozdov, Taro Kimura, "Structure of
   deformed $w_{1+\infty}$ symmetry and topological generalization in Celestial CFT",
   arXiv:2306.11693, https://arxiv.org/abs/2306.11693, DOI:
   https://doi.org/10.1016/j.physletb.2023.138272. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Homological
public import Papers.arxiv_2306_11693.SuperWExtension

/-!
# Topological Twist, BRST Operator, and Topological $\widetilde{W}_\infty$ Algebra

This module formalizes Section 4.2 (`\label{section-topological}`, compiled equations
`(4.15)`--`(4.30)`, `arXiv:2306.11693v4`, lines 661--853) of Pavel Drozdov and Taro Kimura,
*Structure of deformed $w_{1+\infty}$ symmetry and topological generalization in Celestial CFT*
under standard Lean axioms:

1. Extraction of the BRST operator $Q(z) = \oint_\epsilon \frac{\mathrm{d}\bar z}{2\pi\mathrm{i}}
   G^{3/2+}(z, \bar z) = G^{3/2+}_{-1/2}(z)$ from the antiholomorphic mode expansion
   (Theorem 4.2, `(4.15)`--`(4.16)`), with joint-hypothesis
   non-vacuity witness.
2. Contour-integral derivation of the BRST-exact topological generators
   $\hat V^q(w, \bar w) = \{Q, G^{q-}(w, \bar w)\}$ from the $G^{3/2+} G^{q-}$ OPE
   (Theorem 4.3, `\eqref{def-topological-generators}`,
   `(4.17)`--`(4.22)`), including the Pochhammer factor $(2 - p)_p$ that truncates the
   interaction sum to $p \in \{0, 1\}$, joint-hypothesis non-vacuity witness at `pSet = {0, 1}`,
   and explicit $p = 2$ counterexample refuting the untruncated `(4.18)` and `(4.22)` formulas.
3. Connection to the characteristic-free homological BRST theory in
   `PaperLib.Algebra.LieSuperalgebra.Homological`: exact super-Jacobi identities for
   $Q$-exact generators $\hat V_m^q = \{Q, G_{m+1/2}^{q-}\}$ (`(4.23)`--`(4.24)`,
   `\eqref{def-topological-generators-fourier}`, `\eqref{commutators-jacobi}`), an explicit
   $\mathfrak{sl}_2(\mathbb{Q})$ sign counterexample refuting the missing minus sign in `(4.24)`,
   and both abstract and concrete `LieSuperalgebra ℂ` instantiations of the topological
   $\widetilde{W}_\infty$ / $w_\infty$ relations (`(4.26)`--`(4.30)`,
   `\eqref{topological1}`--`\eqref{topological3}`, `\eqref{particular-const}`).
4. Sharp ratio equivalence and non-vacuity of the Mago--Ren--Srikumar--Volovich Jacobi coupling
   constraints `(4.25)`, concrete `WInftyAlgebra` Lie algebra construction for spins $q \ge 2$,
   and the $\lambda \to 0$ contraction limit `(4.28)`--`(4.30)` isolating $p = 1$ with
   $\hat g(q_1, q_2, m, n, 1) = m(q_2 - 1) - n(q_1 - 1) = -\frac{1}{2} N(q_1, q_2, m, n, 1)$.

## Main declarations

* `Papers.arxiv_2306_11693.brstOperatorFromCurrent`,
  `Papers.arxiv_2306_11693.brstOperator_eq_mode_neg_half`,
  `Papers.arxiv_2306_11693.brstOperator_eq_zero_of_not_mem`,
  `Papers.arxiv_2306_11693.brstOperator_eq_mode_neg_half_nonempty`: contour-integral definition
  of the BRST operator $Q(z)$, extraction of the $G^{3/2+}_{-1/2}(z)$ mode, and non-vacuity
  witness (Theorem 4.2, `(4.15)`--`(4.16)`).
* `Papers.arxiv_2306_11693.fermionicPlusMinusOPESingularTerm`,
  `Papers.arxiv_2306_11693.fermionicPlusMinusOPESingular`,
  `Papers.arxiv_2306_11693.fermionicPlusMinusOPESingularTerm_eq_expanded`,
  `Papers.arxiv_2306_11693.topologicalGeneratorTerm`,
  `Papers.arxiv_2306_11693.topologicalGeneratorSum`,
  `Papers.arxiv_2306_11693.topologicalGenerator_add_regular_eq`,
  `Papers.arxiv_2306_11693.topologicalGeneratorTerm_eq_zero_of_two_le`,
  `Papers.arxiv_2306_11693.topologicalGeneratorSum_truncates_at_one`,
  `Papers.arxiv_2306_11693.topologicalGenerator_add_regular_nonempty`,
  `Papers.arxiv_2306_11693.topologicalGeneratorTerm_two_counterexample`: BRST-exact topological
  generators $\hat V^q(w, \bar w)$, truncation at $p \le 1$, non-vacuity witness, and $p = 2$
  counterexample (Theorem 4.3, `(4.17)`--`(4.22)`).
* `Papers.arxiv_2306_11693.topologicalModeGen`,
  `Papers.arxiv_2306_11693.topologicalModeGen_bracket_eq_brst`,
  `Papers.arxiv_2306_11693.brstSuperJacobi_sign_counterexample`,
  `Papers.arxiv_2306_11693.topologicalWSuperalgebra_relations`: BRST super-Jacobi identity,
  $\mathfrak{sl}_2(\mathbb{Q})$ sign counterexample, and abstract `LieSuperalgebra` realization.
* `Papers.arxiv_2306_11693.SatisfiesMagoJacobiCouplings`,
  `Papers.arxiv_2306_11693.satisfiesMagoJacobiCouplings_iff_ratios`,
  `Papers.arxiv_2306_11693.satisfiesMagoJacobiCouplings_nonempty`,
  `Papers.arxiv_2306_11693.wInftyContractionCoeff`,
  `Papers.arxiv_2306_11693.wInftyContractionCoeff_eq_neg_half_structureN_one`,
  `Papers.arxiv_2306_11693.WInftyAlgebra`,
  `Papers.arxiv_2306_11693.wInftyGen`,
  `Papers.arxiv_2306_11693.topologicalVGen`,
  `Papers.arxiv_2306_11693.topologicalGGen`,
  `Papers.arxiv_2306_11693.topologicalBRST`,
  `Papers.arxiv_2306_11693.topologicalWInftySuperalgebra_relations`,
  `Papers.arxiv_2306_11693.rescaledTopologicalStructureConst`,
  `Papers.arxiv_2306_11693.rescaledTopologicalStructureConst_tendsto_zero_of_two_le`,
  `Papers.arxiv_2306_11693.rescaling_exponent_identity`: Jacobi coupling constraints `(4.25)`,
  concrete $w_\infty$ and topological $w_\infty$ Lie superalgebra `(4.27a)`--`(4.30)`, and
  contraction limit.

## Source correspondence

* Section 4.2 Theorem 4.2 (`\label{th-brst-operator}`, `(4.15)`--`(4.16)`, `arXiv:2306.11693v4`,
  lines 663--680): `brstOperatorFromCurrent`, `brstOperator_eq_mode_neg_half`,
  `brstOperator_eq_zero_of_not_mem`, `brstOperator_eq_mode_neg_half_nonempty`.
* Section 4.2 Theorem 4.3 (`\label{th-new-generators}`, `\eqref{def-topological-generators}`,
  `(4.17)`--`(4.22)`, `arXiv:2306.11693v4`, lines 685--749):
  `fermionicPlusMinusOPESingularTerm`, `fermionicPlusMinusOPESingular`,
  `fermionicPlusMinusOPESingularTerm_eq_expanded`, `topologicalGeneratorTerm`,
  `topologicalGeneratorSum`, `topologicalGenerator_add_regular_eq`,
  `topologicalGeneratorTerm_eq_zero_of_two_le`, `topologicalGeneratorSum_truncates_at_one`,
  `topologicalGenerator_add_regular_nonempty`, `topologicalGeneratorTerm_two_counterexample`.
* Section 4.2 Equations `(4.23)`--`(4.25)`, `\eqref{def-topological-generators-fourier}`,
  `\eqref{commutators-jacobi}` (`arXiv:2306.11693v4`, lines 751--809): `topologicalModeGen`,
  `topologicalModeGen_bracket_eq_brst`, `brstSuperJacobi_sign_counterexample`,
  `SatisfiesMagoJacobiCouplings`, `satisfiesMagoJacobiCouplings_iff_ratios`,
  `satisfiesMagoJacobiCouplings_nonempty`.
* Section 4.2 Equations `(4.26)`--`(4.30)`, `\eqref{topological1}`--`\eqref{topological3}`,
  `\eqref{particular-const}` (`arXiv:2306.11693v4`, lines 811--852):
  `topologicalWSuperalgebra_relations`, `wInftyContractionCoeff`,
  `wInftyContractionCoeff_eq_neg_half_structureN_one`, `wInftyContractionCoeff_jacobi`,
  `WInftyAlgebra`, `wInftyGen`, `topologicalVGen`, `topologicalGGen`, `topologicalBRST`,
  `topologicalWInftySuperalgebra_relations`, `rescaledTopologicalStructureConst`,
  `rescaledTopologicalStructureConst_one`,
  `rescaledTopologicalStructureConst_tendsto_zero_of_two_le`, `rescaling_exponent_identity`.

## Formalization Notes

* Section 4.2 Theorem 4.3 (`\label{th-new-generators}`, `(4.18)` and `(4.22)` vs `(4.20)`,
  `arXiv:2306.11693v4`, lines 692--702, 718, and 738--748): evaluating the $x = p$ residue of
  `(4.20)` retains the ascending Pochhammer factor $(2 - p)_p$, which equals $1$ for
  $p \in \{0, 1\}$ but vanishes identically for all $p \ge 2$
  (`topologicalGeneratorTerm_eq_zero_of_two_le`, `topologicalGeneratorTerm_two_counterexample`).
* Section 4.2 Equation `(4.24)` (`\eqref{commutators-jacobi}`, `arXiv:2306.11693v4`,
  lines 767--793): in any Lie superalgebra with homological odd BRST charge $Q$, graded
  skew-symmetry on even $Q$-exact elements gives
  $[[Q, x], [Q, y]] = [Q, [[Q, x], y]] = -[Q, [y, [Q, x]]]$, so swapping $G^{q_1 -}$ and
  $G^{q_2 -}$ carries an overall minus sign (`topologicalModeGen_bracket_eq_brst`,
  `brstSuperJacobi_sign_counterexample`).
-/

@[expose] public section

open Filter Topology MeasureTheory Metric Set Complex

namespace Papers.arxiv_2306_11693

/-! ### Theorem 4.2: BRST operator from contour integration of $G^{3/2+}$ -/

section BRSTOperator

/-- BRST operator $Q(z) := \oint_{|\bar z| = \varepsilon} \frac{\mathrm{d}\bar z}{2\pi\mathrm{i}}
G^{3/2+}(z, \bar z)$ (Theorem 4.2, `(4.15)`--`(4.16)`). -/
noncomputable def brstOperatorFromCurrent (ε : ℝ) (G32Plus : ℂ → ℂ → ℂ) (z : ℂ) : ℂ :=
  contourResidue 0 ε (fun zBar ↦ G32Plus z zBar)

theorem brstOperatorFromCurrent_def (ε : ℝ) (G32Plus : ℂ → ℂ → ℂ) (z : ℂ) :
    brstOperatorFromCurrent ε G32Plus z = contourResidue 0 ε (fun zBar ↦ G32Plus z zBar) :=
  rfl

/-- Theorem 4.2 (`\label{th-brst-operator}`, `(4.15)`--`(4.16)`): for any finite half-integer
Laurent expansion
$G^{3/2+}(z, \bar z) = \sum_{k \in K} G_{k + 1/2}^{3/2+}(z)\, \bar z^{-(k + 1/2) - 3/2}$
(with $-(k + 1/2) - 3/2 = -(k + 2)$), integrating around $|\bar z| = \varepsilon > 0$ isolates
the $r = -1/2$ ($k = -1$) Fourier mode $G_{-1/2}^{3/2+}(z)$. -/
theorem brstOperator_eq_mode_neg_half {ε : ℝ} (hε : 0 < ε) (K : Finset ℤ)
    (G_mode : ℂ → ℂ → ℂ) (G32Plus : ℂ → ℂ → ℂ) (z : ℂ)
    (hG : ∀ zBar ≠ 0,
      G32Plus z zBar =
        ∑ k ∈ K, G_mode ((k : ℂ) + 1 / 2) z * zBar ^ (-((k : ℤ) + 2)))
    (hmem : (-1 : ℤ) ∈ K) :
    brstOperatorFromCurrent ε G32Plus z = G_mode (-1 / 2 : ℂ) z := by
  rw [brstOperatorFromCurrent_def]
  have hcongr :
      contourResidue 0 ε (fun zBar ↦ G32Plus z zBar) =
        contourResidue 0 ε
          (fun zBar ↦ ∑ k ∈ K, G_mode ((k : ℂ) + 1 / 2) z * zBar ^ (-((k : ℤ) + 2))) := by
    refine contourResidue_congr hε.le fun zBar hzBar ↦ ?_
    refine hG zBar ?_
    rw [mem_sphere_zero_iff_norm] at hzBar; exact norm_ne_zero_iff.mp (by linarith)
  rw [hcongr, contourResidue_sum_zpow K (fun k ↦ G_mode ((k : ℂ) + 1 / 2) z)
    (fun k ↦ -((k : ℤ) + 2)) hε]
  have huniq : ∀ k ∈ K,
      (if -((k : ℤ) + 2) = -1 then G_mode ((k : ℂ) + 1 / 2) z else 0) =
        if k = (-1 : ℤ) then G_mode (-1 / 2 : ℂ) z else 0 := by
    intro k _
    by_cases hk : k = -1
    · subst hk
      rw [ite_eq_left (by omega), ite_eq_left rfl]
      congr 1; norm_num
    · rw [ite_eq_right (by omega), ite_eq_right hk]
  rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' K (-1 : ℤ), ite_eq_left hmem]

/-- When $-1/2$ is absent from the half-integer mode support $K$, `brstOperatorFromCurrent`
vanishes identically. -/
theorem brstOperator_eq_zero_of_not_mem {ε : ℝ} (hε : 0 < ε) (K : Finset ℤ)
    (G_mode : ℂ → ℂ → ℂ) (G32Plus : ℂ → ℂ → ℂ) (z : ℂ)
    (hG : ∀ zBar ≠ 0,
      G32Plus z zBar =
        ∑ k ∈ K, G_mode ((k : ℂ) + 1 / 2) z * zBar ^ (-((k : ℤ) + 2)))
    (hnot : (-1 : ℤ) ∉ K) :
    brstOperatorFromCurrent ε G32Plus z = 0 := by
  rw [brstOperatorFromCurrent_def]
  have hcongr :
      contourResidue 0 ε (fun zBar ↦ G32Plus z zBar) =
        contourResidue 0 ε
          (fun zBar ↦ ∑ k ∈ K, G_mode ((k : ℂ) + 1 / 2) z * zBar ^ (-((k : ℤ) + 2))) := by
    refine contourResidue_congr hε.le fun zBar hzBar ↦ ?_
    refine hG zBar ?_
    rw [mem_sphere_zero_iff_norm] at hzBar; exact norm_ne_zero_iff.mp (by linarith)
  rw [hcongr, contourResidue_sum_zpow K (fun k ↦ G_mode ((k : ℂ) + 1 / 2) z)
    (fun k ↦ -((k : ℤ) + 2)) hε]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hne : -((k : ℤ) + 2) ≠ -1 := fun heq ↦ by
    have hk1 : k = -1 := by omega
    subst hk1
    exact hnot hk
  rw [ite_eq_right hne]

/-- Joint-hypothesis non-vacuity witness for `brstOperator_eq_mode_neg_half` (`Theorem 4.2`,
`(4.15)`--`(4.16)`), with two active half-integer modes $k \in \{-1, 0\}$ ($r \in \{-1/2,
1/2\}$) and nonzero BRST mode $G_{-1/2}^{3/2+}(z) \ne 0$. -/
theorem brstOperator_eq_mode_neg_half_nonempty :
    ∃ (ε : ℝ) (K : Finset ℤ) (G_mode : ℂ → ℂ → ℂ) (G32Plus : ℂ → ℂ → ℂ) (z : ℂ),
      0 < ε ∧
      (∀ zBar ≠ 0,
        G32Plus z zBar =
          ∑ k ∈ K, G_mode ((k : ℂ) + 1 / 2) z * zBar ^ (-((k : ℤ) + 2))) ∧
      (-1 : ℤ) ∈ K ∧
      G_mode (-1 / 2 : ℂ) z ≠ 0 ∧
      brstOperatorFromCurrent ε G32Plus z = G_mode (-1 / 2 : ℂ) z ∧
      brstOperatorFromCurrent ε G32Plus z ≠ 0 := by
  let K : Finset ℤ := {-1, 0}
  let G_mode : ℂ → ℂ → ℂ := fun _ _ ↦ 1
  let G32Plus : ℂ → ℂ → ℂ := fun z zBar ↦
    ∑ k ∈ K, G_mode ((k : ℂ) + 1 / 2) z * zBar ^ (-((k : ℤ) + 2))
  have hmem : (-1 : ℤ) ∈ K := by simp [K]
  refine ⟨1, K, G_mode, G32Plus, 0, by norm_num, fun _ _ ↦ rfl, hmem, one_ne_zero, ?_, ?_⟩
  · exact brstOperator_eq_mode_neg_half (by norm_num) K G_mode G32Plus 0 (fun _ _ ↦ rfl) hmem
  · rw [brstOperator_eq_mode_neg_half (by norm_num) K G_mode G32Plus 0 (fun _ _ ↦ rfl) hmem]
    exact one_ne_zero

end BRSTOperator

/-! ### Theorem 4.3: BRST-exact topological generators $\hat V^q(w, \bar w)$ -/

section TopologicalGenerators

/-- Single-order singular OPE kernel for $G^{q_1 +}(z, \bar z) G^{q_2 -}(w, \bar w)$
(`(4.20)`), reusing `fermionicOPESingularTerm` from `SuperWExtension.lean`: since
$\partial_{\bar z}^{p - x}((\bar z - \bar w)^{-1}) = (-1)^{p - x}(p - x)!
(\bar z - \bar w)^{-p + x - 1}$ and $(-1)^x (-1)^{p - x} = (-1)^p$, differentiating
$B(x) W_{\mathrm{out}} + (-1)^p \tilde B(x) \widetilde W_{\mathrm{out}}$ yields
$(-1)^p B(x) W_{\mathrm{out}} + \tilde B(x) \widetilde W_{\mathrm{out}}$
(`fermionicPlusMinusOPESingularTerm_eq_expanded`). -/
noncomputable abbrev fermionicPlusMinusOPESingularTerm (q₁ q₂ : ℂ) (p : ℕ)
    (B B_tilde : ℕ → ℂ) (W_out W_tilde_out : ℂ → ℂ → ℂ)
    (z zBar w wBar : ℂ) : ℂ :=
  fermionicOPESingularTerm q₁ q₂ p B B_tilde W_out W_tilde_out z zBar w wBar

/-- Summed singular OPE kernel for $G^{q_1 +}(z, \bar z) G^{q_2 -}(w, \bar w)$ (`(4.20)`),
reusing `fermionicOPESingular` from `SuperWExtension.lean`. -/
noncomputable abbrev fermionicPlusMinusOPESingular (q₁ q₂ : ℂ) (pSet : Finset ℕ) (κ : ℕ → ℂ)
    (B B_tilde : ℕ → ℕ → ℂ) (W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ)
    (z zBar w wBar : ℂ) : ℂ :=
  fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w wBar

/-- Exact expansion of `fermionicPlusMinusOPESingularTerm (3 / 2 : ℂ) q p` into the explicit
$(\bar z - \bar w)^{-p + x - 1}$ derivative formula `(4.20)` (`arXiv:2306.11693v4`,
lines 712--732). -/
theorem fermionicPlusMinusOPESingularTerm_eq_expanded (q : ℂ) (p : ℕ)
    (B B_tilde : ℕ → ℂ) {W_out W_tilde_out : ℂ → ℂ → ℂ} {z zBar w wBar : ℂ}
    (hzwBar : zBar ≠ wBar) (hW : ContDiffAt ℂ p (W_out w) wBar)
    (hWT : ContDiffAt ℂ p (W_tilde_out w) wBar) :
    fermionicPlusMinusOPESingularTerm (3 / 2 : ℂ) q p B B_tilde W_out W_tilde_out z zBar w wBar =
      (z - w)⁻¹ *
        ∑ x ∈ Finset.range (p + 1),
          (p.choose x : ℂ) * ascPoch (2 - (p : ℂ)) x * descPoch (2 * q - 2 - x) (p - x) *
            (((p - x).factorial : ℕ) : ℂ) *
            iteratedDeriv x
              (fun v ↦ (zBar - v) ^ (-(p : ℤ) + x - 1) *
                ((-1 : ℂ) ^ p * B x * W_out w v + B_tilde x * W_tilde_out w v))
              wBar := by
  rw [fermionicPlusMinusOPESingularTerm, fermionicOPESingularTerm_def]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  let g : ℂ → ℂ := fun v ↦ B x * W_out w v + (-1 : ℂ) ^ p * B_tilde x * W_tilde_out w v
  have hg : ContDiffAt ℂ x g wBar :=
    ((contDiffAt_const.mul hW).add (contDiffAt_const.mul hWT)).of_le (by exact_mod_cast hxp)
  have hcomm := iteratedDeriv_div_sub_comm (g := g) hzwBar hxp hg
  have hq32 : 2 * (3 / 2 : ℂ) - 1 - (p : ℂ) = 2 - (p : ℂ) := by ring
  have hsign1 : (-1 : ℂ) ^ x * (-1 : ℂ) ^ (p - x) = (-1 : ℂ) ^ p := by
    rw [← pow_add, Nat.add_sub_of_le hxp]
  have hsign2 : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hfunc :
      ((-1 : ℂ) ^ p) • (fun v ↦ g v * (zBar - v) ^ (-(p : ℤ) + x - 1)) =
        (fun v ↦ (zBar - v) ^ (-(p : ℤ) + x - 1) *
          ((-1 : ℂ) ^ p * B x * W_out w v + B_tilde x * W_tilde_out w v)) := by
    ext v
    dsimp [g]
    calc
      (-1 : ℂ) ^ p * ((B x * W_out w v + (-1 : ℂ) ^ p * B_tilde x * W_tilde_out w v) *
          (zBar - v) ^ (-(p : ℤ) + x - 1))
        = (zBar - v) ^ (-(p : ℤ) + x - 1) *
            ((-1 : ℂ) ^ p * B x * W_out w v +
              ((-1 : ℂ) ^ p * (-1 : ℂ) ^ p) * B_tilde x * W_tilde_out w v) := by ring
      _ = (zBar - v) ^ (-(p : ℤ) + x - 1) *
            ((-1 : ℂ) ^ p * B x * W_out w v + B_tilde x * W_tilde_out w v) := by
            rw [hsign2, one_mul]
  change (-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * (3 / 2 : ℂ) - 1 - p) x *
      descPoch (2 * q - 2 - x) (p - x) *
      iteratedDeriv (p - x) (fun u ↦ iteratedDeriv x (fun v ↦ g v / (u - v)) wBar) zBar = _
  rw [hq32, hcomm]
  calc
    (-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 - (p : ℂ)) x *
        descPoch (2 * q - 2 - x) (p - x) *
        ((-1 : ℂ) ^ (p - x) * ((p - x).factorial : ℂ) *
          iteratedDeriv x (fun v ↦ g v * (zBar - v) ^ (-(p : ℤ) + x - 1)) wBar)
      = (p.choose x : ℂ) * ascPoch (2 - (p : ℂ)) x * descPoch (2 * q - 2 - x) (p - x) *
          (((p - x).factorial : ℕ) : ℂ) *
          ((-1 : ℂ) ^ p *
            iteratedDeriv x (fun v ↦ g v * (zBar - v) ^ (-(p : ℤ) + x - 1)) wBar) := by
          rw [← hsign1]; ring
    _ = (p.choose x : ℂ) * ascPoch (2 - (p : ℂ)) x * descPoch (2 * q - 2 - x) (p - x) *
          (((p - x).factorial : ℕ) : ℂ) *
          iteratedDeriv x
            (fun v ↦ (zBar - v) ^ (-(p : ℤ) + x - 1) *
              ((-1 : ℂ) ^ p * B x * W_out w v + B_tilde x * W_tilde_out w v))
            wBar := by
          rw [← hfunc, iteratedDeriv_const_smul_field, smul_eq_mul]

/-- Single-order topological generator term in Theorem 4.3 (`(4.18)` and `(4.22)`), retaining
the exact ascending Pochhammer factor $(2 - p)_p$ from $x = p$:
$(z - w)^{-1} (2 - p)_p \partial_{\bar w}^p
\bigl((-1)^p B_{3/2, q}^{p, p} \widetilde{W}_p(w, \bar w) +
\tilde B_{3/2, q}^{p, p} \doublewidetilde{W}_p(w, \bar w)\bigr)$. -/
noncomputable def topologicalGeneratorTerm (p : ℕ)
    (B_32_q B_tilde_32_q : ℕ → ℂ) (W_out W_tilde_out : ℂ → ℂ → ℂ)
    (z w wBar : ℂ) : ℂ :=
  (z - w)⁻¹ * ascPoch (2 - (p : ℂ)) p *
    iteratedDeriv p
      (fun v ↦ (-1 : ℂ) ^ p * B_32_q p * W_out w v + B_tilde_32_q p * W_tilde_out w v)
      wBar

/-- Summed BRST-exact topological generator $\hat V^q(w, \bar w)$ in Theorem 4.3 (`(4.18)` and
`(4.22)`). -/
noncomputable def topologicalGeneratorSum (pSet : Finset ℕ) (κ : ℕ → ℂ)
    (B_32_q B_tilde_32_q : ℕ → ℕ → ℂ) (W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ)
    (z w wBar : ℂ) : ℂ :=
  ∑ p ∈ pSet,
    (κ p / 2) * topologicalGeneratorTerm p (B_32_q p) (B_tilde_32_q p)
      (W_out p) (W_tilde_out p) z w wBar

theorem topologicalGeneratorTerm_def (p : ℕ)
    (B_32_q B_tilde_32_q : ℕ → ℂ) (W_out W_tilde_out : ℂ → ℂ → ℂ)
    (z w wBar : ℂ) :
    topologicalGeneratorTerm p B_32_q B_tilde_32_q W_out W_tilde_out z w wBar =
      (z - w)⁻¹ * ascPoch (2 - (p : ℂ)) p *
        iteratedDeriv p
          (fun v ↦ (-1 : ℂ) ^ p * B_32_q p * W_out w v + B_tilde_32_q p * W_tilde_out w v)
          wBar :=
  rfl

theorem topologicalGeneratorSum_def (pSet : Finset ℕ) (κ : ℕ → ℂ)
    (B_32_q B_tilde_32_q : ℕ → ℕ → ℂ) (W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ)
    (z w wBar : ℂ) :
    topologicalGeneratorSum pSet κ B_32_q B_tilde_32_q W_out W_tilde_out z w wBar =
      ∑ p ∈ pSet,
        (κ p / 2) * topologicalGeneratorTerm p (B_32_q p) (B_tilde_32_q p)
          (W_out p) (W_tilde_out p) z w wBar :=
  rfl

private lemma circleIntegrable_const_mul_top {c : ℂ} {R : ℝ} (a : ℂ) {f : ℂ → ℂ}
    (hf : CircleIntegrable f c R) :
    CircleIntegrable (fun z ↦ a * f z) c R := by
  simpa only [smul_eq_mul] using hf.const_fun_smul (a := a)

private lemma circleIntegrable_mixedIteratedDeriv_top {wBar : ℂ} {R : ℝ} (hR : 0 < R)
    {x p : ℕ} (hxp : x ≤ p) {g : ℂ → ℂ} (hg : ContDiffAt ℂ x g wBar) :
    CircleIntegrable
      (fun zBar ↦ iteratedDeriv (p - x) (fun u ↦ iteratedDeriv x (fun v ↦ g v / (u - v)) wBar)
        zBar) wBar R := by
  refine ContinuousOn.circleIntegrable hR.le fun zBar hzBar ↦ ?_
  have hne : zBar ≠ wBar := sub_ne_zero.mp (by
    rw [mem_sphere_iff_norm] at hzBar; intro h; rw [h, norm_zero] at hzBar; linarith)
  have hev :
      (fun u ↦ iteratedDeriv (p - x)
        (fun u' ↦ iteratedDeriv x (fun v ↦ g v / (u' - v)) wBar) u) =ᶠ[nhds zBar]
      (fun u ↦ ∑ j ∈ Finset.range (x + 1),
        (-1 : ℂ) ^ (p - x) * (x.choose j : ℂ) * (((p - j).factorial : ℕ) : ℂ) *
          iteratedDeriv j g wBar * (u - wBar) ^ (-(p : ℤ) + j - 1)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with u hu
    exact iteratedDeriv_div_sub_sum hu hxp hg
  refine (ContinuousAt.congr_of_eventuallyEq ?_ hev).continuousWithinAt
  induction (Finset.range (x + 1)) using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).zpow₀ _ (Or.inl (sub_ne_zero.mpr hne)))).add ih

/-- Theorem 4.3 (`\label{th-new-generators}`, `\eqref{def-topological-generators}`,
`(4.17)`--`(4.22)`): integrating $G^{3/2+}(z, \bar z) G^{q-}(w, \bar w)$ (plus any remainder
holomorphic in $\bar z$ on $\overline{B}(\bar w, R)$) around $|\bar z - \bar w| = R > 0$
collapses the $x$-sum to $x = p$ via $\oint_{\bar w} (\bar z - \bar w)^{-p+x-1}
\frac{\mathrm{d}\bar z}{2\pi\mathrm{i}} = \delta_{p, x}$ (`(4.21)`), yielding
`topologicalGeneratorSum pSet κ B_32_q B_tilde_32_q W_out W_tilde_out z w wBar`. -/
theorem topologicalGenerator_add_regular_eq {R : ℝ} (hR : 0 < R) (q : ℂ)
    (pSet : Finset ℕ) (κ : ℕ → ℂ) (B_32_q B_tilde_32_q : ℕ → ℕ → ℂ)
    {W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ} (z w wBar : ℂ)
    (hW : ∀ p ∈ pSet, ContDiffAt ℂ p (W_out p w) wBar)
    (hWT : ∀ p ∈ pSet, ContDiffAt ℂ p (W_tilde_out p w) wBar)
    {R_reg : ℂ → ℂ} (hR_holo : DifferentiableOn ℂ R_reg (closedBall wBar R)) :
    contourResidue wBar R
        (fun zBar ↦
          fermionicPlusMinusOPESingular (3 / 2 : ℂ) q pSet κ B_32_q B_tilde_32_q
            W_out W_tilde_out z zBar w wBar + R_reg zBar) =
      topologicalGeneratorSum pSet κ B_32_q B_tilde_32_q W_out W_tilde_out z w wBar := by
  let G_comb : ℕ → ℕ → ℂ → ℂ := fun p x v ↦
    B_32_q p x * W_out p w v + (-1 : ℂ) ^ p * B_tilde_32_q p x * W_tilde_out p w v
  have hG_smooth : ∀ p ∈ pSet, ∀ x : ℕ, ContDiffAt ℂ p (G_comb p x) wBar := fun p hp x ↦
    (contDiffAt_const.mul (hW p hp)).add (contDiffAt_const.mul (hWT p hp))
  have h_int_p : ∀ p ∈ pSet,
      CircleIntegrable
        (fun zBar ↦ (κ p / 2) *
          fermionicPlusMinusOPESingularTerm (3 / 2 : ℂ) q p (B_32_q p) (B_tilde_32_q p)
            (W_out p) (W_tilde_out p) z zBar w wBar) wBar R := by
    intro p hp
    have hfn :
        (fun zBar ↦ (κ p / 2) *
          fermionicPlusMinusOPESingularTerm (3 / 2 : ℂ) q p (B_32_q p) (B_tilde_32_q p)
            (W_out p) (W_tilde_out p) z zBar w wBar) =
        (fun zBar ↦ ((κ p / 2) * (z - w)⁻¹) *
          ∑ x ∈ Finset.range (p + 1),
            ((-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * (3 / 2 : ℂ) - 1 - p) x *
              descPoch (2 * q - 2 - x) (p - x)) *
            iteratedDeriv (p - x)
              (fun u ↦ iteratedDeriv x (fun v ↦ G_comb p x v / (u - v)) wBar) zBar) := by
      funext zBar
      rw [fermionicPlusMinusOPESingularTerm, fermionicOPESingularTerm_def]
      dsimp [G_comb]
      rw [← mul_assoc, Finset.mul_sum]
    rw [hfn]
    refine circleIntegrable_const_mul_top _ (CircleIntegrable.fun_sum _ fun x hx ↦ ?_)
    have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    exact circleIntegrable_const_mul_top _
      (circleIntegrable_mixedIteratedDeriv_top hR hxp
        ((hG_smooth p hp x).of_le (by exact_mod_cast hxp)))
  have h_int_sing :
      CircleIntegrable
        (fun zBar ↦
          ∑ p ∈ pSet, (κ p / 2) *
            fermionicPlusMinusOPESingularTerm (3 / 2 : ℂ) q p (B_32_q p) (B_tilde_32_q p)
              (W_out p) (W_tilde_out p) z zBar w wBar) wBar R :=
    CircleIntegrable.fun_sum pSet h_int_p
  have h_add_eq :
      (fun zBar ↦
        fermionicPlusMinusOPESingular (3 / 2 : ℂ) q pSet κ B_32_q B_tilde_32_q
          W_out W_tilde_out z zBar w wBar + R_reg zBar) =
      (fun zBar ↦
        (∑ p ∈ pSet, (κ p / 2) *
          fermionicPlusMinusOPESingularTerm (3 / 2 : ℂ) q p (B_32_q p) (B_tilde_32_q p)
            (W_out p) (W_tilde_out p) z zBar w wBar) + R_reg zBar) := by
    funext zBar
    rw [fermionicPlusMinusOPESingular, fermionicOPESingular_def]
  rw [h_add_eq, contourResidue_add h_int_sing
      (ContinuousOn.circleIntegrable hR.le (hR_holo.continuousOn.mono sphere_subset_closedBall)),
    contourResidue_eq_zero_of_differentiableOn hR hR_holo, add_zero]
  rw [contourResidue_finset_sum pSet wBar R _ h_int_p, topologicalGeneratorSum_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hfn :
      (fun zBar ↦ (κ p / 2) *
        fermionicPlusMinusOPESingularTerm (3 / 2 : ℂ) q p (B_32_q p) (B_tilde_32_q p)
          (W_out p) (W_tilde_out p) z zBar w wBar) =
      (fun zBar ↦ ((κ p / 2) * (z - w)⁻¹) *
        ∑ x ∈ Finset.range (p + 1),
          ((-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * (3 / 2 : ℂ) - 1 - p) x *
            descPoch (2 * q - 2 - x) (p - x)) *
          iteratedDeriv (p - x)
            (fun u ↦ iteratedDeriv x (fun v ↦ G_comb p x v / (u - v)) wBar) zBar) := by
    funext zBar
    rw [fermionicPlusMinusOPESingularTerm, fermionicOPESingularTerm_def]
    dsimp [G_comb]
    rw [← mul_assoc, Finset.mul_sum]
  rw [hfn, contourResidue_const_mul,
    contourResidue_finset_sum _ wBar R _ (fun x hx ↦
      circleIntegrable_const_mul_top _ (by
        have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        exact circleIntegrable_mixedIteratedDeriv_top hR hxp
          ((hG_smooth p hp x).of_le (by exact_mod_cast hxp))))]
  have hdiv : ∀ (x : ℕ),
      (fun zBar ↦ iteratedDeriv (p - x)
        (fun u ↦ iteratedDeriv x (fun v ↦ G_comb p x v / (u - v)) wBar) zBar) =
      (fun zBar ↦ iteratedDeriv (p - x)
        (fun u ↦ iteratedDeriv x (fun v ↦ (u - v)⁻¹ * G_comb p x v) wBar) zBar) := fun x ↦ by
    funext zBar; simp only [div_eq_inv_mul]
  have hsum_x :
      (∑ x ∈ Finset.range (p + 1),
        ((-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * (3 / 2 : ℂ) - 1 - p) x *
          descPoch (2 * q - 2 - x) (p - x)) *
        contourResidue wBar R
          (fun zBar ↦ iteratedDeriv (p - x)
            (fun u ↦ iteratedDeriv x (fun v ↦ G_comb p x v / (u - v)) wBar) zBar)) =
      ascPoch (2 - (p : ℂ)) p *
        iteratedDeriv p
          (fun v ↦ (-1 : ℂ) ^ p * B_32_q p p * W_out p w v +
            B_tilde_32_q p p * W_tilde_out p w v) wBar := by
    rw [Finset.sum_eq_single p
      (fun x hx hne ↦ by
        have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        rw [hdiv x, contourResidue_mixedIteratedDeriv_div_sub hR hxp
            ((hG_smooth p hp x).of_le (by exact_mod_cast hxp)),
          ite_eq_right hne.symm, mul_zero])
      (fun hnot ↦ absurd (Finset.self_mem_range_succ p) hnot)]
    rw [hdiv p, contourResidue_mixedIteratedDeriv_div_sub hR le_rfl (hG_smooth p hp p),
      ite_eq_left rfl]
    have hq32 : 2 * (3 / 2 : ℂ) - 1 - (p : ℂ) = 2 - (p : ℂ) := by ring
    have hsign : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    simp only [Nat.choose_self, Nat.sub_self, descPoch_zero, Nat.cast_one, hq32]
    have hfunc :
        ((-1 : ℂ) ^ p * 1 * ascPoch (2 - (p : ℂ)) p * 1) • G_comb p p =
          (ascPoch (2 - (p : ℂ)) p) •
            (fun v ↦ (-1 : ℂ) ^ p * B_32_q p p * W_out p w v +
              B_tilde_32_q p p * W_tilde_out p w v) := by
      ext v
      dsimp [G_comb]
      calc
        ((-1 : ℂ) ^ p * 1 * ascPoch (2 - (p : ℂ)) p * 1) *
            (B_32_q p p * W_out p w v + (-1 : ℂ) ^ p * B_tilde_32_q p p * W_tilde_out p w v)
          = ascPoch (2 - (p : ℂ)) p *
              ((-1 : ℂ) ^ p * B_32_q p p * W_out p w v +
                ((-1 : ℂ) ^ p * (-1 : ℂ) ^ p) * B_tilde_32_q p p * W_tilde_out p w v) := by ring
        _ = ascPoch (2 - (p : ℂ)) p *
              ((-1 : ℂ) ^ p * B_32_q p p * W_out p w v +
                B_tilde_32_q p p * W_tilde_out p w v) := by rw [hsign, one_mul]
    calc
      (-1 : ℂ) ^ p * 1 * ascPoch (2 - (p : ℂ)) p * 1 * iteratedDeriv p (G_comb p p) wBar
        = iteratedDeriv p (((-1 : ℂ) ^ p * 1 * ascPoch (2 - (p : ℂ)) p * 1) • G_comb p p) wBar := by
          rw [iteratedDeriv_const_smul_field, smul_eq_mul]
      _ = iteratedDeriv p
            ((ascPoch (2 - (p : ℂ)) p) •
              (fun v ↦ (-1 : ℂ) ^ p * B_32_q p p * W_out p w v +
                B_tilde_32_q p p * W_tilde_out p w v)) wBar := by rw [hfunc]
      _ = ascPoch (2 - (p : ℂ)) p *
            iteratedDeriv p
              (fun v ↦ (-1 : ℂ) ^ p * B_32_q p p * W_out p w v +
                B_tilde_32_q p p * W_tilde_out p w v) wBar := by
          rw [iteratedDeriv_const_smul_field, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun x _ ↦ contourResidue_const_mul _ _ _ _),
    hsum_x, topologicalGeneratorTerm_def]
  ring

/-- For every interaction order $p \ge 2$, the Pochhammer factor $(2 - p)_p$ vanishes, so
`topologicalGeneratorTerm p ... = 0`. -/
theorem topologicalGeneratorTerm_eq_zero_of_two_le {p : ℕ} (hp : 2 ≤ p)
    (B_32_q B_tilde_32_q : ℕ → ℂ) (W_out W_tilde_out : ℂ → ℂ → ℂ)
    (z w wBar : ℂ) :
    topologicalGeneratorTerm p B_32_q B_tilde_32_q W_out W_tilde_out z w wBar = 0 := by
  rw [topologicalGeneratorTerm_def, ascPoch_two_sub_self_of_two_le (R := ℂ) hp, mul_zero, zero_mul]

/-- Exact truncation of `topologicalGeneratorSum` (`Theorem 4.3`) to interaction orders
$p \in \mathrm{pSet} \cap \{0, 1\}$. -/
theorem topologicalGeneratorSum_truncates_at_one (pSet : Finset ℕ) (κ : ℕ → ℂ)
    (B_32_q B_tilde_32_q : ℕ → ℕ → ℂ) (W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ)
    (z w wBar : ℂ) :
    topologicalGeneratorSum pSet κ B_32_q B_tilde_32_q W_out W_tilde_out z w wBar =
      ∑ p ∈ pSet.filter (fun p ↦ p ≤ 1),
        (κ p / 2) * topologicalGeneratorTerm p (B_32_q p) (B_tilde_32_q p)
          (W_out p) (W_tilde_out p) z w wBar := by
  rw [topologicalGeneratorSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ≤ 1
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp, topologicalGeneratorTerm_eq_zero_of_two_le (by omega), mul_zero]

/-- Joint-hypothesis non-vacuity witness for `topologicalGenerator_add_regular_eq`
(`Theorem 4.3`, `(4.17)`--`(4.22)`) with `pSet = {0, 1}`, nonzero coupling $\kappa$,
nonzero structure constants $B_{3/2, q}, \tilde B_{3/2, q}$, nonzero output currents
$W_{\mathrm{out}}, \widetilde W_{\mathrm{out}}$, and nonzero regular remainder
$R_{\mathrm{reg}} \equiv 1$, yielding a nonzero topological generator. -/
theorem topologicalGenerator_add_regular_nonempty :
    ∃ (R : ℝ) (q : ℂ) (pSet : Finset ℕ) (κ : ℕ → ℂ)
      (B_32_q B_tilde_32_q : ℕ → ℕ → ℂ)
      (W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ) (z w wBar : ℂ) (R_reg : ℂ → ℂ),
      0 < R ∧
      pSet = {0, 1} ∧
      (∀ p ∈ pSet, κ p ≠ 0) ∧
      (∀ p ∈ pSet, ∀ x ∈ Finset.range (p + 1), B_32_q p x ≠ 0 ∧ B_tilde_32_q p x ≠ 0) ∧
      (∀ p ∈ pSet, ContDiffAt ℂ p (W_out p w) wBar) ∧
      (∀ p ∈ pSet, ContDiffAt ℂ p (W_tilde_out p w) wBar) ∧
      (∀ p ∈ pSet, W_out p w wBar ≠ 0 ∧ W_tilde_out p w wBar ≠ 0) ∧
      DifferentiableOn ℂ R_reg (closedBall wBar R) ∧
      (∀ zBar, R_reg zBar = 1) ∧
      contourResidue wBar R
          (fun zBar ↦
            fermionicPlusMinusOPESingular (3 / 2 : ℂ) q pSet κ B_32_q B_tilde_32_q
              W_out W_tilde_out z zBar w wBar + R_reg zBar) =
        topologicalGeneratorSum pSet κ B_32_q B_tilde_32_q W_out W_tilde_out z w wBar ∧
      topologicalGeneratorSum pSet κ B_32_q B_tilde_32_q W_out W_tilde_out z w wBar ≠ 0 := by
  let pSet : Finset ℕ := {0, 1}
  let κ : ℕ → ℂ := fun _ ↦ 2
  let B_32_q : ℕ → ℕ → ℂ := fun _ _ ↦ 1
  let B_tilde_32_q : ℕ → ℕ → ℂ := fun _ _ ↦ 1
  let W_out : ℕ → ℂ → ℂ → ℂ := fun _ _ v ↦ v + 1
  let W_tilde_out : ℕ → ℂ → ℂ → ℂ := fun _ _ _ ↦ 1
  let R_reg : ℂ → ℂ := fun _ ↦ 1
  have hW : ∀ p ∈ pSet, ContDiffAt ℂ p (W_out p 0) 0 :=
    fun _ _ ↦ (contDiff_id.add contDiff_const).contDiffAt
  have hWT : ∀ p ∈ pSet, ContDiffAt ℂ p (W_tilde_out p 0) 0 :=
    fun _ _ ↦ contDiffAt_const
  have hR_holo : DifferentiableOn ℂ R_reg (closedBall 0 1) := differentiableOn_const 1
  have hsum :
      topologicalGeneratorSum pSet κ B_32_q B_tilde_32_q W_out W_tilde_out 1 0 0 = 1 := by
    rw [topologicalGeneratorSum_def, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1),
      topologicalGeneratorTerm_def, topologicalGeneratorTerm_def]
    have hfn1 :
        (fun v : ℂ ↦ (-1 : ℂ) ^ 1 * B_32_q 1 1 * W_out 1 0 v +
          B_tilde_32_q 1 1 * W_tilde_out 1 0 v) = (fun v : ℂ ↦ -v) := by
      funext v; simp [B_32_q, B_tilde_32_q, W_out, W_tilde_out]
    have hd1 : iteratedDeriv 1 (fun v : ℂ ↦ -v) 0 = -1 := by
      rw [iteratedDeriv_one]
      simp
    have hap1 : ascPoch (2 - ((1 : ℕ) : ℂ)) 1 = 1 := by
      rw [ascPoch_one]; norm_num
    simp only [Nat.cast_zero, sub_zero, ascPoch_zero, iteratedDeriv_zero, hfn1, hd1, hap1]
    norm_num [κ, B_32_q, B_tilde_32_q, W_out, W_tilde_out]
  refine ⟨1, 2, pSet, κ, B_32_q, B_tilde_32_q, W_out, W_tilde_out, 1, 0, 0, R_reg,
    by norm_num, rfl, fun _ _ ↦ two_ne_zero, fun _ _ _ _ ↦ ⟨one_ne_zero, one_ne_zero⟩,
    hW, hWT, fun _ _ ↦ ⟨by simp [W_out], one_ne_zero⟩, hR_holo, fun _ ↦ rfl,
    topologicalGenerator_add_regular_eq (by norm_num) 2 pSet κ B_32_q B_tilde_32_q 1 0 0 hW hWT
      hR_holo, ?_⟩
  rw [hsum]
  exact one_ne_zero

/-- Counterexample at $p = 2$ refuting the untruncated $p \ge 2$ formula in Theorem 4.3
(`(4.18)` and `(4.22)`, `arXiv:2306.11693v4`, lines 692--702 and 738--748):
for $z \ne w$, $B_{3/2, q}^{2, 2} = 1$, $\tilde B_{3/2, q}^{2, 2} = 0$, and
$\widetilde W_2(w, v) = v^2$, the exact `topologicalGeneratorTerm` vanishes (due to
$(2 - 2)_2 = 0$), as does the contour residue of `fermionicPlusMinusOPESingular (3 / 2) q {2}`,
whereas omitting $(2 - p)_p$ yields the nonzero value $2(z - w)^{-1} \ne 0$. -/
theorem topologicalGeneratorTerm_two_counterexample :
    ∃ (R : ℝ) (q : ℂ) (κ : ℕ → ℂ) (B_32_q B_tilde_32_q : ℕ → ℕ → ℂ)
      (W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ) (z w wBar : ℂ),
      0 < R ∧
      z ≠ w ∧
      κ 2 ≠ 0 ∧
      B_32_q 2 2 = 1 ∧
      B_tilde_32_q 2 2 = 0 ∧
      (∀ v, W_out 2 w v = v ^ 2) ∧
      (∀ p ∈ ({2} : Finset ℕ), ContDiffAt ℂ p (W_out p w) wBar) ∧
      (∀ p ∈ ({2} : Finset ℕ), ContDiffAt ℂ p (W_tilde_out p w) wBar) ∧
      topologicalGeneratorTerm 2 (B_32_q 2) (B_tilde_32_q 2) (W_out 2) (W_tilde_out 2)
        z w wBar = 0 ∧
      (z - w)⁻¹ *
        iteratedDeriv 2
          (fun v ↦ (-1 : ℂ) ^ 2 * B_32_q 2 2 * W_out 2 w v +
            B_tilde_32_q 2 2 * W_tilde_out 2 w v) wBar ≠ 0 ∧
      contourResidue wBar R
          (fun zBar ↦
            fermionicPlusMinusOPESingular (3 / 2 : ℂ) q {2} κ B_32_q B_tilde_32_q
              W_out W_tilde_out z zBar w wBar) = 0 ∧
      (κ 2 / 2) *
        ((z - w)⁻¹ *
          iteratedDeriv 2
            (fun v ↦ (-1 : ℂ) ^ 2 * B_32_q 2 2 * W_out 2 w v +
              B_tilde_32_q 2 2 * W_tilde_out 2 w v) wBar) ≠ 0 := by
  let κ : ℕ → ℂ := fun _ ↦ 2
  let B_32_q : ℕ → ℕ → ℂ := fun _ _ ↦ 1
  let B_tilde_32_q : ℕ → ℕ → ℂ := fun _ _ ↦ 0
  let W_out : ℕ → ℂ → ℂ → ℂ := fun _ _ v ↦ v ^ 2
  let W_tilde_out : ℕ → ℂ → ℂ → ℂ := fun _ _ _ ↦ 0
  have hW : ∀ p ∈ ({2} : Finset ℕ), ContDiffAt ℂ p (W_out p 0) 0 :=
    fun _ _ ↦ (contDiff_id.pow 2).contDiffAt
  have hWT : ∀ p ∈ ({2} : Finset ℕ), ContDiffAt ℂ p (W_tilde_out p 0) 0 :=
    fun _ _ ↦ contDiffAt_const
  have hfn2 :
      (fun v : ℂ ↦ (-1 : ℂ) ^ 2 * B_32_q 2 2 * W_out 2 0 v +
        B_tilde_32_q 2 2 * W_tilde_out 2 0 v) = (fun v : ℂ ↦ v ^ 2) := by
    funext v; simp [B_32_q, B_tilde_32_q, W_out, W_tilde_out]
  have hd2 : iteratedDeriv 2 (fun v : ℂ ↦ v ^ 2) 0 = 2 := by
    have hd_fun : deriv (fun v : ℂ ↦ v ^ 2) = fun v : ℂ ↦ 2 * v := by
      funext v
      simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_fun]
    simp
  have huntrunc :
      ((1 : ℂ) - 0)⁻¹ *
        iteratedDeriv 2
          (fun v ↦ (-1 : ℂ) ^ 2 * B_32_q 2 2 * W_out 2 0 v +
            B_tilde_32_q 2 2 * W_tilde_out 2 0 v) 0 = 2 := by
    rw [hfn2, hd2]; norm_num
  have hres :
      contourResidue 0 1
          (fun zBar ↦
            fermionicPlusMinusOPESingular (3 / 2 : ℂ) 2 {2} κ B_32_q B_tilde_32_q
              W_out W_tilde_out 1 zBar 0 0) = 0 := by
    have hadd :
        contourResidue 0 1
            (fun zBar ↦
              fermionicPlusMinusOPESingular (3 / 2 : ℂ) 2 {2} κ B_32_q B_tilde_32_q
                W_out W_tilde_out 1 zBar 0 0 + (0 : ℂ)) =
          topologicalGeneratorSum {2} κ B_32_q B_tilde_32_q W_out W_tilde_out 1 0 0 :=
      topologicalGenerator_add_regular_eq (by norm_num) 2 {2} κ B_32_q B_tilde_32_q 1 0 0
        hW hWT (differentiableOn_const 0)
    simpa only [add_zero, topologicalGeneratorSum_def, Finset.sum_singleton,
      topologicalGeneratorTerm_eq_zero_of_two_le le_rfl, mul_zero] using hadd
  refine ⟨1, 2, κ, B_32_q, B_tilde_32_q, W_out, W_tilde_out, 1, 0, 0,
    by norm_num, one_ne_zero, two_ne_zero, rfl, rfl, fun _ ↦ rfl, hW, hWT,
    topologicalGeneratorTerm_eq_zero_of_two_le le_rfl _ _ _ _ _ _ _,
    by rw [huntrunc]; exact two_ne_zero,
    hres,
    by rw [huntrunc]; norm_num [κ]⟩

end TopologicalGenerators

/-! ### BRST super-Jacobi identity and concrete topological $\widetilde{W}_\infty$ algebra -/

section TopologicalSuperalgebra

/-- Fourier mode of a BRST-exact topological generator $\hat V_m^q := [Q, G_{m+1/2}^{q-}]$
(`(4.23)`, `\eqref{def-topological-generators-fourier}`) inside a Lie superalgebra `(L, ℒ)`. -/
def topologicalModeGen {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (Q G_mode : L) : L :=
  LieSuperalgebra.bracket ℒ Q G_mode

theorem topologicalModeGen_def {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (Q G_mode : L) :
    topologicalModeGen ℒ Q G_mode = LieSuperalgebra.bracket ℒ Q G_mode :=
  rfl

/-- BRST super-Jacobi identity for topological mode generators (`(4.24)`,
`\eqref{commutators-jacobi}`): in any Lie superalgebra `(L, ℒ)` with homological odd BRST charge
$Q$ (`[Q, Q] = 0`, `ad_Q^2 = 0`) and odd fermionic modes $G_1, G_2 \in \mathcal{L}_1$, both
$Q$-exact bosonic generators $\hat V_1 = [Q, G_1]$ and $\hat V_2 = [Q, G_2]$ are even and
$Q$-closed, and satisfy
$[\hat V_1, \hat V_2] = [Q, [\hat V_1, G_2]] = -[Q, [G_2, [Q, G_1]]]$. -/
theorem topologicalModeGen_bracket_eq_brst {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {Q : L} (hQ : LieSuperalgebra.IsHomologicalOdd ℒ Q)
    {G₁ G₂ : L} (hG₁ : G₁ ∈ ℒ 1) (hG₂ : G₂ ∈ ℒ 1) :
    topologicalModeGen ℒ Q G₁ ∈ ℒ 0 ∧
      LieSuperalgebra.bracket ℒ Q (topologicalModeGen ℒ Q G₁) = 0 ∧
      topologicalModeGen ℒ Q G₂ ∈ ℒ 0 ∧
      LieSuperalgebra.bracket ℒ Q (topologicalModeGen ℒ Q G₂) = 0 ∧
      LieSuperalgebra.bracket ℒ (topologicalModeGen ℒ Q G₁) (topologicalModeGen ℒ Q G₂) =
        LieSuperalgebra.bracket ℒ Q
          (LieSuperalgebra.bracket ℒ (topologicalModeGen ℒ Q G₁) G₂) ∧
      LieSuperalgebra.bracket ℒ (topologicalModeGen ℒ Q G₁) (topologicalModeGen ℒ Q G₂) =
        -LieSuperalgebra.bracket ℒ Q
          (LieSuperalgebra.bracket ℒ G₂ (topologicalModeGen ℒ Q G₁)) ∧
      LieSuperalgebra.bracket ℒ (topologicalModeGen ℒ Q G₁) (topologicalModeGen ℒ Q G₂) ∈
        LieSuperalgebra.homologicalBoundaries ℒ Q :=
  ⟨hQ.bracket_mem_zero hG₁,
   hQ.bracket_bracket_self G₁,
   hQ.bracket_mem_zero hG₂,
   hQ.bracket_bracket_self G₂,
   hQ.bracket_exact_exact hG₁ G₂,
   hQ.bracket_exact_exact_eq_neg hG₁ G₂,
   ⟨LieSuperalgebra.bracket ℒ (topologicalModeGen ℒ Q G₁) G₂,
     (hQ.bracket_exact_exact hG₁ G₂).symm⟩⟩

/-- Concrete non-abelian counterexample on $\mathfrak{sl}_2(\mathbb{Q})$ inside
`LieSuperalgebra.oddTangentBRSTLieSuperalgebra ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)`
refuting the missing minus sign in `(4.24)` (`\eqref{commutators-jacobi}`, `arXiv:2306.11693v4`,
lines 767--793): $[[Q, G_1], [Q, G_2]] = -[Q, [G_2, [Q, G_1]]] \ne +[Q, [G_2, [Q, G_1]]]$. -/
theorem brstSuperJacobi_sign_counterexample :
    let G := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ
    let _ := LieSuperalgebra.oddTangentBRSTLieSuperalgebra ℚ G
    let ℒ := Superalgebra.prodGrading ℚ G (G × ℚ)
    let Q := LieSuperalgebra.brstCharge ℚ G
    ∃ G₁ G₂ : G × (G × ℚ),
      G₁ ∈ ℒ 1 ∧ G₂ ∈ ℒ 1 ∧
        LieSuperalgebra.bracket ℒ (topologicalModeGen ℒ Q G₁) (topologicalModeGen ℒ Q G₂) =
          -LieSuperalgebra.bracket ℒ Q
            (LieSuperalgebra.bracket ℒ G₂ (topologicalModeGen ℒ Q G₁)) ∧
        LieSuperalgebra.bracket ℒ (topologicalModeGen ℒ Q G₁) (topologicalModeGen ℒ Q G₂) ≠
          LieSuperalgebra.bracket ℒ Q
            (LieSuperalgebra.bracket ℒ G₂ (topologicalModeGen ℒ Q G₁)) :=
  LieSuperalgebra.oddTangentBRST_sign_sensitive_sl2_rat

/-- Concrete realization of the topological $\widetilde{W}_\infty$ Lie superalgebra relations
(`(4.27a)`--`(4.27c)`, `\eqref{topological1}`--`\eqref{topological3}`) on any bosonic topological
Lie algebra $(\mathfrak{g}, [\cdot, \cdot])$ via `LieSuperalgebra.oddTangentBRSTLieSuperalgebra`:
with $\hat V(u) = (u, (0, 0))$, $\hat G(u) = (0, (u, 0))$, and $Q = (0, (0, 1))$, we have
$[Q, \hat G(u)] = \hat V(u)$, $[\hat V(u), \hat V(v)] = \hat V([u, v])$,
$[\hat V(u), \hat G(v)] = \hat G([u, v])$, and $[\hat G(u), \hat G(v)] = 0$, and the full
graded Jacobi identity holds identically. -/
theorem topologicalWSuperalgebra_relations {R G : Type*} [CommRing R] [LieRing G]
    [LieAlgebra R G] (u v : G) :
    let _ := LieSuperalgebra.oddTangentBRSTLieSuperalgebra R G
    let ℒ := Superalgebra.prodGrading R G (G × R)
    let Q := LieSuperalgebra.brstCharge R G
    let V : G → G × (G × R) := fun x ↦ (x, (0, 0))
    let G_odd : G → G × (G × R) := fun x ↦ (0, (x, 0))
    LieSuperalgebra.IsHomologicalOdd ℒ Q ∧
      LieSuperalgebra.bracket ℒ Q (G_odd u) = V u ∧
      LieSuperalgebra.bracket ℒ (V u) (V v) = V ⁅u, v⁆ ∧
      LieSuperalgebra.bracket ℒ (V u) (G_odd v) = G_odd ⁅u, v⁆ ∧
      LieSuperalgebra.bracket ℒ (G_odd u) (G_odd v) = 0 := by
  let _ := LieSuperalgebra.oddTangentBRSTLieSuperalgebra R G
  refine ⟨LieSuperalgebra.isHomologicalOdd_brstCharge R G,
    LieSuperalgebra.oddTangentBRST_bracket_brstCharge_odd R G u, ?_, ?_, ?_⟩
  · change (LieSuperalgebra.oddTangentBRSTLieSuperalgebra R G).bracket (u, (0, 0)) (v, (0, 0)) =
      (⁅u, v⁆, (0, 0))
    simp
  · change (LieSuperalgebra.oddTangentBRSTLieSuperalgebra R G).bracket (u, (0, 0)) (0, (v, 0)) =
      (0, (⁅u, v⁆, 0))
    simp
  · change (LieSuperalgebra.oddTangentBRSTLieSuperalgebra R G).bracket (0, (u, 0)) (0, (v, 0)) = 0
    simp [Prod.zero_eq_mk]

end TopologicalSuperalgebra

/-! ### Jacobi coupling constraints `(4.25)` and $w_\infty$ contraction limit -/

section ContractionAndCouplings

/-- Coupling-constant constraints `(4.25)` of Mago--Ren--Srikumar--Volovich ensuring the
Jacobi identity for the deformed $\widetilde{W}_{1+\infty}$ algebra (`arXiv:2306.11693v4`,
lines 798--808). -/
def SatisfiesMagoJacobiCouplings (κ : ℤ → ℤ → ℤ → ℂ) : Prop :=
  κ 0 1 1 * κ 0 2 2 = κ 1 1 2 * κ (-2) 2 2 ∧
    3 * κ (-1) 1 1 * κ 1 1 2 = κ 1 1 1 * κ (-1) 1 2 ∧
    κ (-1) 1 1 = κ 0 0 1 ∧
    (κ 0 1 1) ^ 2 = 2 * κ 1 1 1 * κ (-1) 1 1

theorem satisfiesMagoJacobiCouplings_def (κ : ℤ → ℤ → ℤ → ℂ) :
    SatisfiesMagoJacobiCouplings κ =
      (κ 0 1 1 * κ 0 2 2 = κ 1 1 2 * κ (-2) 2 2 ∧
        3 * κ (-1) 1 1 * κ 1 1 2 = κ 1 1 1 * κ (-1) 1 2 ∧
        κ (-1) 1 1 = κ 0 0 1 ∧
        (κ 0 1 1) ^ 2 = 2 * κ 1 1 1 * κ (-1) 1 1) :=
  rfl

/-- Equivalence of `SatisfiesMagoJacobiCouplings κ` with the four printed ratio/coupling
equations in `(4.25)` (`arXiv:2306.11693v4`, lines 798--808) whenever the denominator
couplings $\kappa_{-2,2,2}, \kappa_{0,2,2}, \kappa_{-1,1,2}, \kappa_{1,1,2}$ are nonzero. -/
theorem satisfiesMagoJacobiCouplings_iff_ratios {κ : ℤ → ℤ → ℤ → ℂ}
    (h_neg2 : κ (-2) 2 2 ≠ 0) (h_022 : κ 0 2 2 ≠ 0)
    (h_neg1 : κ (-1) 1 2 ≠ 0) (h_112 : κ 1 1 2 ≠ 0) :
    SatisfiesMagoJacobiCouplings κ ↔
      (κ 0 1 1 / κ (-2) 2 2 = κ 1 1 2 / κ 0 2 2 ∧
        κ (-1) 1 1 / κ (-1) 1 2 = κ 1 1 1 / (3 * κ 1 1 2) ∧
        κ (-1) 1 1 = κ 0 0 1 ∧
        (κ 0 1 1) ^ 2 = 2 * κ 1 1 1 * κ (-1) 1 1) := by
  have h3 : 3 * κ 1 1 2 ≠ 0 := mul_ne_zero (by norm_num) h_112
  rw [satisfiesMagoJacobiCouplings_def, div_eq_div_iff h_neg2 h_022, div_eq_div_iff h_neg1 h3]
  have hmul : κ (-1) 1 1 * (3 * κ 1 1 2) = 3 * κ (-1) 1 1 * κ 1 1 2 := by ring
  rw [hmul]

/-- Non-vacuity witness for `SatisfiesMagoJacobiCouplings` with all eight participating
three-point couplings strictly nonzero. -/
theorem satisfiesMagoJacobiCouplings_nonempty :
    ∃ κ : ℤ → ℤ → ℤ → ℂ,
      SatisfiesMagoJacobiCouplings κ ∧
        κ 0 1 1 ≠ 0 ∧ κ (-2) 2 2 ≠ 0 ∧ κ 1 1 2 ≠ 0 ∧ κ 0 2 2 ≠ 0 ∧
        κ (-1) 1 1 ≠ 0 ∧ κ (-1) 1 2 ≠ 0 ∧ κ 1 1 1 ≠ 0 ∧ κ 0 0 1 ≠ 0 := by
  let κ : ℤ → ℤ → ℤ → ℂ
    | 1, 1, 1 => 2
    | -1, 1, 1 => 1
    | 0, 0, 1 => 1
    | 0, 1, 1 => 2
    | 1, 1, 2 => 2
    | -1, 1, 2 => 3
    | -2, 2, 2 => 3
    | 0, 2, 2 => 3
    | _, _, _ => 0
  refine ⟨κ, ⟨by norm_num [κ], by norm_num [κ], by norm_num [κ], by norm_num [κ]⟩,
    by norm_num [κ], by norm_num [κ], by norm_num [κ], by norm_num [κ],
    by norm_num [κ], by norm_num [κ], by norm_num [κ], by norm_num [κ]⟩

/-- Leading $w_\infty$ topological structure constant
$\hat g(q_1, q_2, m, n, 1) = m(q_2 - 1) - n(q_1 - 1)$ (`(4.30)`, `\eqref{particular-const}`). -/
def wInftyContractionCoeff {R : Type*} [Ring R] (q₁ q₂ m n : R) : R :=
  m * (q₂ - 1) - n * (q₁ - 1)

theorem wInftyContractionCoeff_def {R : Type*} [Ring R] (q₁ q₂ m n : R) :
    wInftyContractionCoeff q₁ q₂ m n = m * (q₂ - 1) - n * (q₁ - 1) :=
  rfl

/-- Exact identification of the $w_\infty$ contraction structure constant with the $p = 1$
deformed structure function (`(4.30)` vs `structureN_one`):
$\hat g(q_1, q_2, m, n, 1) = -\frac{1}{2} N(q_1, q_2, m, n, 1)$ over every commutative ring
with $2$ invertible (in particular over $\mathbb{C}$). -/
theorem wInftyContractionCoeff_eq_neg_half_structureN_one (q₁ q₂ m n : ℂ) :
    wInftyContractionCoeff q₁ q₂ m n = -(1 / 2 : ℂ) * structureN q₁ q₂ m n 1 := by
  rw [wInftyContractionCoeff_def, structureN_one]
  ring

/-- Polynomial Jacobi identity for the $w_\infty$ bracket
$[v_m^{q_1}, v_n^{q_2}] = (m(q_2 - 1) - n(q_1 - 1)) v_{m+n}^{q_1+q_2-2}$. -/
theorem wInftyContractionCoeff_jacobi {R : Type*} [CommRing R]
    (q₁ q₂ q₃ m n k : R) :
    wInftyContractionCoeff q₁ (q₂ + q₃ - 2) m (n + k) *
        wInftyContractionCoeff q₂ q₃ n k +
      wInftyContractionCoeff q₂ (q₃ + q₁ - 2) n (k + m) *
        wInftyContractionCoeff q₃ q₁ k m +
      wInftyContractionCoeff q₃ (q₁ + q₂ - 2) k (m + n) *
        wInftyContractionCoeff q₁ q₂ m n = 0 := by
  simp only [wInftyContractionCoeff_def]
  ring

/-- Concrete vector-space carrier for the $w_\infty$ Lie algebra with conformal spins $q \ge 2$
and Fourier modes $m \in \mathbb{Z}$, storing spin $q \ge 2$ at index
$(q - 2, m) \in \mathbb{N} \times \mathbb{Z}$. -/
@[ext]
structure WInftyAlgebra where
  /-- Underlying finitely supported coefficient map on `(q - 2, m) ∈ ℕ × ℤ`. -/
  toFinsupp : (ℕ × ℤ) →₀ ℂ

instance : Zero WInftyAlgebra := ⟨⟨0⟩⟩
noncomputable instance : Add WInftyAlgebra := ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩
noncomputable instance : Neg WInftyAlgebra := ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩
noncomputable instance : Sub WInftyAlgebra := ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩
noncomputable instance : SMul ℕ WInftyAlgebra := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩
noncomputable instance : SMul ℤ WInftyAlgebra := ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩
noncomputable instance : SMul ℂ WInftyAlgebra := ⟨fun c x ↦ ⟨c • x.toFinsupp⟩⟩

noncomputable instance : AddCommGroup WInftyAlgebra :=
  Function.Injective.addCommGroup WInftyAlgebra.toFinsupp (fun _ _ ↦ WInftyAlgebra.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance : Module ℂ WInftyAlgebra :=
  Function.Injective.module ℂ ⟨⟨WInftyAlgebra.toFinsupp, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ WInftyAlgebra.ext) (fun _ _ ↦ rfl)

/-- Basis generator $v_m^q$ of `WInftyAlgebra` for conformal spin $q \ge 2$ and Fourier mode
$m \in \mathbb{Z}$, stored at index $(q - 2, m)$. -/
noncomputable def wInftyGen (q : ℕ) (m : ℤ) : WInftyAlgebra :=
  ⟨Finsupp.single (q - 2, m) 1⟩

theorem wInftyGen_def (q : ℕ) (m : ℤ) :
    wInftyGen q m = ⟨Finsupp.single (q - 2, m) 1⟩ :=
  rfl

theorem wInftyGen_ne_zero (q : ℕ) (m : ℤ) : wInftyGen q m ≠ 0 := by
  intro h
  have h1 : (wInftyGen q m).toFinsupp (q - 2, m) = (0 : WInftyAlgebra).toFinsupp (q - 2, m) :=
    congrArg (fun x : WInftyAlgebra ↦ x.toFinsupp (q - 2, m)) h
  have h0 : (0 : WInftyAlgebra).toFinsupp (q - 2, m) = 0 := rfl
  rw [wInftyGen_def, h0] at h1
  simp at h1

private noncomputable def wInftyBasis (a : ℕ × ℤ) : WInftyAlgebra :=
  ⟨Finsupp.single a 1⟩

private noncomputable def wInftyBasisBracket (a b : ℕ × ℤ) : WInftyAlgebra :=
  wInftyContractionCoeff ((a.1 + 2 : ℕ) : ℂ) ((b.1 + 2 : ℕ) : ℂ) (a.2 : ℂ) (b.2 : ℂ) •
    wInftyBasis (a.1 + b.1, a.2 + b.2)

/-- Bilinear $w_\infty$ Lie bracket on `WInftyAlgebra` extending
$[v_m^{q_1}, v_n^{q_2}] = (m(q_2 - 1) - n(q_1 - 1))\, v_{m+n}^{q_1+q_2-2}$. -/
noncomputable def wInftyBracket : WInftyAlgebra →ₗ[ℂ] WInftyAlgebra →ₗ[ℂ] WInftyAlgebra :=
  let toFinsupp : WInftyAlgebra →ₗ[ℂ] ((ℕ × ℤ) →₀ ℂ) :=
    { toFun := WInftyAlgebra.toFinsupp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let basisBracket : (ℕ × ℤ) → (ℕ × ℤ) → WInftyAlgebra := fun a b ↦
    ⟨wInftyContractionCoeff ((a.1 + 2 : ℕ) : ℂ) ((b.1 + 2 : ℕ) : ℂ) (a.2 : ℂ) (b.2 : ℂ) •
      Finsupp.single (a.1 + b.1, a.2 + b.2) 1⟩
  let aux : (ℕ × ℤ) → WInftyAlgebra →ₗ[ℂ] WInftyAlgebra := fun a ↦
    (Finsupp.lsum ℂ (fun b : ℕ × ℤ ↦
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (basisBracket a b))).comp toFinsupp
  (Finsupp.lsum ℂ (fun a : ℕ × ℤ ↦
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (aux a))).comp toFinsupp

private lemma wInftyBracket_basis_apply (a b : ℕ × ℤ) :
    wInftyBracket (wInftyBasis a) (wInftyBasis b) = wInftyBasisBracket a b := by
  dsimp only [wInftyBracket, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, wInftyBasis]
  rw [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
  dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
  rfl

private lemma wInftyAlgebra_induction {P : WInftyAlgebra → Prop}
    (h0 : P 0)
    (hbasis : ∀ (a : ℕ × ℤ) (c : ℂ), P (c • wInftyBasis a))
    (hadd : ∀ x y : WInftyAlgebra, P x → P y → P (x + y))
    (x : WInftyAlgebra) : P x := by
  rcases x with ⟨f⟩
  induction f using Finsupp.induction with
  | zero => exact h0
  | @single_add a c f _ _ ih =>
    have hsingle : (⟨Finsupp.single a c⟩ : WInftyAlgebra) = c • wInftyBasis a := by
      ext i
      change (Finsupp.single a c) i = c • (Finsupp.single a (1 : ℂ)) i
      simp [Finsupp.single_apply]
    have hsum : (⟨Finsupp.single a c + f⟩ : WInftyAlgebra) =
        (⟨Finsupp.single a c⟩ : WInftyAlgebra) + ⟨f⟩ := rfl
    rw [hsum, hsingle]
    exact hadd _ _ (hbasis a c) ih

private lemma wInftyBracket_basis_self (a : ℕ × ℤ) :
    wInftyBracket (wInftyBasis a) (wInftyBasis a) = 0 := by
  rw [wInftyBracket_basis_apply, wInftyBasisBracket, wInftyContractionCoeff_def]
  simp

private lemma wInftyBracket_basis_skew (a b : ℕ × ℤ) :
    wInftyBracket (wInftyBasis a) (wInftyBasis b) +
      wInftyBracket (wInftyBasis b) (wInftyBasis a) = 0 := by
  rw [wInftyBracket_basis_apply, wInftyBracket_basis_apply, wInftyBasisBracket, wInftyBasisBracket,
    add_comm b.1 a.1, add_comm b.2 a.2, ← add_smul, wInftyContractionCoeff_def,
    wInftyContractionCoeff_def]
  have hzero :
      ((a.2 : ℂ) * (((b.1 + 2 : ℕ) : ℂ) - 1) - (b.2 : ℂ) * (((a.1 + 2 : ℕ) : ℂ) - 1)) +
        ((b.2 : ℂ) * (((a.1 + 2 : ℕ) : ℂ) - 1) - (a.2 : ℂ) * (((b.1 + 2 : ℕ) : ℂ) - 1)) = 0 := by
    ring
  rw [hzero, zero_smul]

private lemma wInftyBracket_skew (x y : WInftyAlgebra) :
    wInftyBracket x y + wInftyBracket y x = 0 := by
  have hbasis_left : ∀ (a : ℕ × ℤ) (z : WInftyAlgebra),
      wInftyBracket (wInftyBasis a) z + wInftyBracket z (wInftyBasis a) = 0 := by
    intro a z
    refine wInftyAlgebra_induction (P := fun z' ↦
        wInftyBracket (wInftyBasis a) z' + wInftyBracket z' (wInftyBasis a) = 0)
      (by simp)
      (fun b c ↦ by
        simp only [map_smul, LinearMap.smul_apply, ← smul_add, wInftyBracket_basis_skew,
          smul_zero])
      (fun u v hu hv ↦ by
        simp only [map_add, LinearMap.add_apply]
        rw [add_add_add_comm, hu, hv, add_zero])
      z
  refine wInftyAlgebra_induction (P := fun x' ↦ ∀ z, wInftyBracket x' z + wInftyBracket z x' = 0)
    (fun _ ↦ by simp)
    (fun a c z ↦ by
      simp only [LinearMap.smul_apply, map_smul, ← smul_add, hbasis_left, smul_zero])
    (fun u v hu hv z ↦ by
      simp only [LinearMap.add_apply, map_add]
      rw [add_add_add_comm, hu, hv, add_zero])
    x y

theorem wInftyBracket_self (x : WInftyAlgebra) :
    wInftyBracket x x = 0 := by
  refine wInftyAlgebra_induction (P := fun x' ↦ wInftyBracket x' x' = 0)
    (by simp) (fun a c ↦ ?_) (fun u v hu hv ↦ ?_) x
  · simp only [LinearMap.smul_apply, map_smul, wInftyBracket_basis_self, smul_zero]
  · simp only [LinearMap.add_apply, map_add]
    rw [hu, hv, zero_add, add_zero, wInftyBracket_skew v u]

private lemma wInftyBracket_basis_jacobi (a b c : ℕ × ℤ) :
    wInftyBracket (wInftyBasis a) (wInftyBracket (wInftyBasis b) (wInftyBasis c)) =
      wInftyBracket (wInftyBracket (wInftyBasis a) (wInftyBasis b)) (wInftyBasis c) +
        wInftyBracket (wInftyBasis b) (wInftyBracket (wInftyBasis a) (wInftyBasis c)) := by
  rw [wInftyBracket_basis_apply, wInftyBracket_basis_apply, wInftyBracket_basis_apply]
  dsimp only [wInftyBasisBracket]
  simp only [map_smul, LinearMap.smul_apply]
  rw [wInftyBracket_basis_apply, wInftyBracket_basis_apply, wInftyBracket_basis_apply]
  dsimp only [wInftyBasisBracket]
  rw [smul_smul, smul_smul, smul_smul]
  have hidx1 : (a.1 + (b.1 + c.1), a.2 + (b.2 + c.2)) =
      ((a.1 + b.1) + c.1, (a.2 + b.2) + c.2) := by
    ext <;> dsimp <;> omega
  have hidx2 : (b.1 + (a.1 + c.1), b.2 + (a.2 + c.2)) =
      ((a.1 + b.1) + c.1, (a.2 + b.2) + c.2) := by
    ext <;> dsimp <;> omega
  rw [hidx1, hidx2, ← add_smul]
  congr 1
  simp only [wInftyContractionCoeff_def, Nat.cast_add, Nat.cast_ofNat, Int.cast_add]
  ring

theorem wInftyBracket_jacobi (x y z : WInftyAlgebra) :
    wInftyBracket x (wInftyBracket y z) =
      wInftyBracket (wInftyBracket x y) z + wInftyBracket y (wInftyBracket x z) := by
  have h1 : ∀ (a b : ℕ × ℤ) (w : WInftyAlgebra),
      wInftyBracket (wInftyBasis a) (wInftyBracket (wInftyBasis b) w) =
        wInftyBracket (wInftyBracket (wInftyBasis a) (wInftyBasis b)) w +
          wInftyBracket (wInftyBasis b) (wInftyBracket (wInftyBasis a) w) := by
    intro a b w
    refine wInftyAlgebra_induction (P := fun w' ↦
        wInftyBracket (wInftyBasis a) (wInftyBracket (wInftyBasis b) w') =
          wInftyBracket (wInftyBracket (wInftyBasis a) (wInftyBasis b)) w' +
            wInftyBracket (wInftyBasis b) (wInftyBracket (wInftyBasis a) w'))
      (by simp)
      (fun c r ↦ by
        simp only [map_smul]
        rw [wInftyBracket_basis_jacobi, smul_add])
      (fun u v hu hv ↦ by
        simp only [map_add]
        rw [hu, hv]; abel)
      w
  have h2 : ∀ (a : ℕ × ℤ) (v w : WInftyAlgebra),
      wInftyBracket (wInftyBasis a) (wInftyBracket v w) =
        wInftyBracket (wInftyBracket (wInftyBasis a) v) w +
          wInftyBracket v (wInftyBracket (wInftyBasis a) w) := by
    intro a v w
    refine wInftyAlgebra_induction (P := fun v' ↦ ∀ w',
        wInftyBracket (wInftyBasis a) (wInftyBracket v' w') =
          wInftyBracket (wInftyBracket (wInftyBasis a) v') w' +
            wInftyBracket v' (wInftyBracket (wInftyBasis a) w'))
      (fun _ ↦ by simp)
      (fun b r w' ↦ by
        simp only [map_smul, LinearMap.smul_apply]
        rw [h1, smul_add])
      (fun u v' hu hv w' ↦ by
        simp only [map_add, LinearMap.add_apply]
        rw [hu, hv]; abel)
      v w
  refine wInftyAlgebra_induction (P := fun x' ↦ ∀ y' z',
      wInftyBracket x' (wInftyBracket y' z') =
        wInftyBracket (wInftyBracket x' y') z' + wInftyBracket y' (wInftyBracket x' z'))
    (fun _ _ ↦ by simp)
    (fun a r y' z' ↦ by
      simp only [LinearMap.smul_apply, map_smul]
      rw [h2, smul_add])
    (fun u v hu hv y' z' ↦ by
      simp only [LinearMap.add_apply, map_add]
      rw [hu, hv]; abel)
    x y z

noncomputable instance : LieRing WInftyAlgebra where
  bracket x y := wInftyBracket x y
  add_lie x y z := by
    change wInftyBracket (x + y) z = wInftyBracket x z + wInftyBracket y z
    simp
  lie_add x y z := by
    change wInftyBracket x (y + z) = wInftyBracket x y + wInftyBracket x z
    simp
  lie_self := wInftyBracket_self
  leibniz_lie := wInftyBracket_jacobi

noncomputable instance : LieAlgebra ℂ WInftyAlgebra where
  lie_smul c x y := by
    change wInftyBracket x (c • y) = c • wInftyBracket x y
    simp

/-- Exact $w_\infty$ Lie bracket on basis generators (`(4.29a)`--`(4.30)`): for $q_1, q_2 \ge 2$
and $m, n \in \mathbb{Z}$,
$[v_m^{q_1}, v_n^{q_2}] = \hat g(q_1, q_2, m, n, 1)\, v_{m + n}^{q_1 + q_2 - 2}$. -/
theorem wInftyGen_bracket {q₁ q₂ : ℕ} (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (m n : ℤ) :
    ⁅wInftyGen q₁ m, wInftyGen q₂ n⁆ =
      wInftyContractionCoeff (q₁ : ℂ) (q₂ : ℂ) (m : ℂ) (n : ℂ) •
        wInftyGen (q₁ + q₂ - 2) (m + n) := by
  change wInftyBracket (wInftyBasis (q₁ - 2, m)) (wInftyBasis (q₂ - 2, n)) = _
  rw [wInftyBracket_basis_apply]
  dsimp only [wInftyBasisBracket]
  have hq1_eq : (q₁ - 2) + 2 = q₁ := by omega
  have hq2_eq : (q₂ - 2) + 2 = q₂ := by omega
  have hq12_eq : (q₁ - 2) + (q₂ - 2) = (q₁ + q₂ - 2) - 2 := by omega
  rw [hq1_eq, hq2_eq, hq12_eq]
  rfl

/-- Even bosonic generator $\hat V_m^q = (v_m^q, (0, 0))$ of the concrete topological $w_\infty$
Lie superalgebra `LieSuperalgebra.oddTangentBRSTLieSuperalgebra ℂ WInftyAlgebra` (`(4.23)`,
`(4.27a)`--`(4.29b)`). -/
noncomputable def topologicalVGen (q : ℕ) (m : ℤ) :
    WInftyAlgebra × (WInftyAlgebra × ℂ) :=
  (wInftyGen q m, (0, 0))

theorem topologicalVGen_def (q : ℕ) (m : ℤ) :
    topologicalVGen q m = (wInftyGen q m, (0, 0)) :=
  rfl

/-- Odd fermionic generator $\hat G_{m + 1/2}^q = (0, (v_m^q, 0))$ of the concrete topological
$w_\infty$ Lie superalgebra `LieSuperalgebra.oddTangentBRSTLieSuperalgebra ℂ WInftyAlgebra`
(`(4.23)`, `(4.27a)`--`(4.29b)`). -/
noncomputable def topologicalGGen (q : ℕ) (m : ℤ) :
    WInftyAlgebra × (WInftyAlgebra × ℂ) :=
  (0, (wInftyGen q m, 0))

theorem topologicalGGen_def (q : ℕ) (m : ℤ) :
    topologicalGGen q m = (0, (wInftyGen q m, 0)) :=
  rfl

/-- Odd BRST charge $Q = (0, (0, 1))$ of the concrete topological $w_\infty$ Lie superalgebra
(`(4.15)`, `(4.23)`). -/
def topologicalBRST : WInftyAlgebra × (WInftyAlgebra × ℂ) :=
  LieSuperalgebra.brstCharge ℂ WInftyAlgebra

theorem topologicalBRST_def :
    topologicalBRST = LieSuperalgebra.brstCharge ℂ WInftyAlgebra :=
  rfl

/-- Complete verification of the topological $w_\infty$ Lie superalgebra relations
(`(4.23)`, `(4.27a)`--`(4.27c)`, `(4.29a)`--`(4.30)`,
`\eqref{topological1}`--`\eqref{topological3}`, `\eqref{particular-const}`) on
`LieSuperalgebra.oddTangentBRSTLieSuperalgebra ℂ WInftyAlgebra`, together with explicit non-vacuity
witnesses at spin $q = 2$. -/
theorem topologicalWInftySuperalgebra_relations {q₁ q₂ : ℕ} (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂)
    (m n : ℤ) :
    let instSuper := LieSuperalgebra.oddTangentBRSTLieSuperalgebra ℂ WInftyAlgebra
    let ℒ := Superalgebra.prodGrading ℂ WInftyAlgebra (WInftyAlgebra × ℂ)
    @LieSuperalgebra.IsHomologicalOdd ℂ (WInftyAlgebra × (WInftyAlgebra × ℂ)) _ _ _ ℒ _
      instSuper topologicalBRST ∧
      topologicalVGen q₁ m ∈ ℒ 0 ∧
      topologicalGGen q₁ m ∈ ℒ 1 ∧
      @LieSuperalgebra.bracket ℂ (WInftyAlgebra × (WInftyAlgebra × ℂ)) _ _ _ ℒ _
          instSuper topologicalBRST (topologicalGGen q₁ m) = topologicalVGen q₁ m ∧
      @LieSuperalgebra.bracket ℂ (WInftyAlgebra × (WInftyAlgebra × ℂ)) _ _ _ ℒ _
          instSuper (topologicalVGen q₁ m) (topologicalVGen q₂ n) =
        wInftyContractionCoeff (q₁ : ℂ) (q₂ : ℂ) (m : ℂ) (n : ℂ) •
          topologicalVGen (q₁ + q₂ - 2) (m + n) ∧
      @LieSuperalgebra.bracket ℂ (WInftyAlgebra × (WInftyAlgebra × ℂ)) _ _ _ ℒ _
          instSuper (topologicalVGen q₁ m) (topologicalGGen q₂ n) =
        wInftyContractionCoeff (q₁ : ℂ) (q₂ : ℂ) (m : ℂ) (n : ℂ) •
          topologicalGGen (q₁ + q₂ - 2) (m + n) ∧
      @LieSuperalgebra.bracket ℂ (WInftyAlgebra × (WInftyAlgebra × ℂ)) _ _ _ ℒ _
          instSuper (topologicalGGen q₁ m) (topologicalGGen q₂ n) = 0 ∧
      topologicalVGen 2 1 ≠ 0 ∧
      topologicalGGen 2 1 ≠ 0 ∧
      @LieSuperalgebra.bracket ℂ (WInftyAlgebra × (WInftyAlgebra × ℂ)) _ _ _ ℒ _
          instSuper (topologicalVGen 2 1) (topologicalVGen 2 0) ≠ 0 := by
  let _ := LieSuperalgebra.oddTangentBRSTLieSuperalgebra ℂ WInftyAlgebra
  have hv21 : topologicalVGen 2 1 ≠ 0 := by
    intro h
    exact wInftyGen_ne_zero 2 1 (congrArg Prod.fst h)
  have hg21 : topologicalGGen 2 1 ≠ 0 := by
    intro h
    exact wInftyGen_ne_zero 2 1 (congrArg (fun x ↦ x.2.1) h)
  have hbr_vv : ∀ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (j k : ℤ),
      (LieSuperalgebra.oddTangentBRSTLieSuperalgebra ℂ WInftyAlgebra).bracket
          (topologicalVGen a j) (topologicalVGen b k) =
        wInftyContractionCoeff (a : ℂ) (b : ℂ) (j : ℂ) (k : ℂ) •
          topologicalVGen (a + b - 2) (j + k) := by
    intro a b ha hb j k
    change (LieSuperalgebra.oddTangentBRSTLieSuperalgebra ℂ WInftyAlgebra).bracket
        (wInftyGen a j, (0, 0)) (wInftyGen b k, (0, 0)) =
      wInftyContractionCoeff (a : ℂ) (b : ℂ) (j : ℂ) (k : ℂ) •
        (wInftyGen (a + b - 2) (j + k), (0, 0))
    simp only [LieSuperalgebra.oddTangentBRST_bracket_apply, add_zero, lie_zero,
      zero_lie, Prod.smul_mk, smul_zero, wInftyGen_bracket ha hb j k]
  refine ⟨LieSuperalgebra.isHomologicalOdd_brstCharge ℂ WInftyAlgebra,
    by simp [topologicalVGen_def],
    by simp [topologicalGGen_def],
    LieSuperalgebra.oddTangentBRST_bracket_brstCharge_odd ℂ WInftyAlgebra (wInftyGen q₁ m),
    hbr_vv q₁ q₂ hq₁ hq₂ m n,
    ?_,
    ?_,
    hv21,
    hg21,
    ?_⟩
  · change (LieSuperalgebra.oddTangentBRSTLieSuperalgebra ℂ WInftyAlgebra).bracket
        (wInftyGen q₁ m, (0, 0)) (0, (wInftyGen q₂ n, 0)) =
      wInftyContractionCoeff (q₁ : ℂ) (q₂ : ℂ) (m : ℂ) (n : ℂ) •
        (0, (wInftyGen (q₁ + q₂ - 2) (m + n), 0))
    simp only [LieSuperalgebra.oddTangentBRST_bracket_apply, zero_smul, add_zero, lie_zero,
      Prod.smul_mk, smul_zero, wInftyGen_bracket hq₁ hq₂ m n]
  · change (LieSuperalgebra.oddTangentBRSTLieSuperalgebra ℂ WInftyAlgebra).bracket
        (0, (wInftyGen q₁ m, 0)) (0, (wInftyGen q₂ n, 0)) = 0
    simp [Prod.zero_eq_mk]
  · change (LieSuperalgebra.oddTangentBRSTLieSuperalgebra ℂ WInftyAlgebra).bracket
        (topologicalVGen 2 1) (topologicalVGen 2 0) ≠ 0
    rw [hbr_vv 2 2 le_rfl le_rfl 1 0]
    have hcoeff : wInftyContractionCoeff ((2 : ℕ) : ℂ) ((2 : ℕ) : ℂ) ((1 : ℤ) : ℂ) ((0 : ℤ) : ℂ) =
        1 := by
      simp only [wInftyContractionCoeff_def, Nat.cast_ofNat, Int.cast_one, Int.cast_zero]
      norm_num
    rw [hcoeff, one_smul]
    exact hv21

/-- Rescaled topological structure constant $\hat g_\lambda(q_1, q_2, m, n, p) :=
\lambda^{p - 1} \hat g(q_1, q_2, m, n, p)$ arising from $v_m^q \to \lambda^{q - 2} \hat V_m^q$
in `(4.28)`--`(4.30)`. -/
def rescaledTopologicalStructureConst {R : Type*} [MonoidWithZero R] (lam : R) (p : ℕ)
    (gHat : R) : R :=
  lam ^ (p - 1) * gHat

theorem rescaledTopologicalStructureConst_def {R : Type*} [MonoidWithZero R] (lam : R) (p : ℕ)
    (gHat : R) :
    rescaledTopologicalStructureConst lam p gHat = lam ^ (p - 1) * gHat :=
  rfl

/-- At $p = 1$, the rescaled structure constant $\hat g_\lambda$ is independent of $\lambda$ and
equals $\hat g(q_1, q_2, m, n, 1)$. -/
@[simp, grind =]
theorem rescaledTopologicalStructureConst_one {R : Type*} [MonoidWithZero R] (lam : R)
    (gHat : R) :
    rescaledTopologicalStructureConst lam 1 gHat = gHat := by
  simp [rescaledTopologicalStructureConst_def]

/-- For every higher-derivative order $p \ge 2$, the rescaled structure constant
$\lambda^{p - 1} \hat g(q_1, q_2, m, n, p)$ vanishes in the contraction limit $\lambda \to 0$. -/
theorem rescaledTopologicalStructureConst_tendsto_zero_of_two_le {p : ℕ} (hp : 2 ≤ p)
    (gHat : ℂ) :
    Tendsto (fun lam : ℂ ↦ rescaledTopologicalStructureConst lam p gHat) (nhds 0) (nhds 0) := by
  have hp1 : p - 1 ≠ 0 := by omega
  have hpow : Tendsto (fun lam : ℂ ↦ lam ^ (p - 1)) (nhds 0) (nhds ((0 : ℂ) ^ (p - 1))) :=
    (continuous_pow (p - 1)).tendsto 0
  rw [zero_pow hp1] at hpow
  simpa only [rescaledTopologicalStructureConst_def, zero_mul] using hpow.mul_const gHat

/-- Rescaling exponent identity explaining `(4.28)`--`(4.29b)` (`arXiv:2306.11693v4`,
lines 832--848): under $v_m^q \to \lambda^{q - 2} \hat V_m^q$ and
$G_m^q \to \lambda^{q - 2} \hat G_m^q$, the $p$-th bracket channel
$[\hat V_m^{q_1}, \hat V_n^{q_2}] \supset
\hat g(q_1, q_2, m, n, p)\, \hat V_{m+n}^{q_1 + q_2 - p - 1}$ acquires the net power
$\lambda^{(q_1 - 2) + (q_2 - 2) - ((q_1 + q_2 - p - 1) - 2)} = \lambda^{p - 1}$. -/
theorem rescaling_exponent_identity (q₁ q₂ p : ℤ) :
    (q₁ - 2) + (q₂ - 2) - ((q₁ + q₂ - p - 1) - 2) = p - 1 := by
  ring

end ContractionAndCouplings

end Papers.arxiv_2306_11693

