module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge R. Bolaños-Servín, "Asymptotic
   equivalence of a subclass of WCLT non degenerate GKSL generator", arXiv:2305.10514 (v2),
   https://arxiv.org/abs/2305.10514v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10514.WCLTAsymptoticEquivalence

/-!
# Errata Counterexamples and Non-Degenerate Domain Witness

This module provides compiling Lean 4 counterexamples on genuine carriers for the four minor
statement discrepancies in Bolaños-Servín (`arXiv:2305.10514v2`), together with an explicit
non-degenerate intended-domain witness for **Theorem 20**:
1. **Proposition 3** (`exists_cp_cyclicDiagInvariant_not_cyclicShift_kraus`): On $n = 2$, the
   depolarizing channel $\Phi(x) = \frac{1}{2}\mathrm{tr}(x) I_2$ is completely positive
   (`Matrix.IsCompletelyPositive`) and leaves every cyclic-diagonal subspace $\mathcal{B}_l$
   invariant, yet has Choi rank $4 > 2$ and admits no $2$-term Kraus representation
   $\Phi(x) = \sum_{l=0}^{1} L_l^* x L_l$.
2. **Lemma 17(1)** (`not_lemma17_part1_strict_of_nonneg`): On $n = 3$ with $\Gamma_1^- = 1$,
   $\Gamma_2^- = 0$, and $\Gamma_1^+ = \Gamma_2^+ = 0$ ($\Gamma_m^\pm \ge 0$, $s = 1 > 0$), taking
   $j = 1$ and $k = 1$ yields $\frac{s(1) + s(2)}{2} = 1 = s$, showing that non-strict $\le$ is
   sharp unless $\Gamma_m^+ > 0$.
3. **Lemma 17(2)** (`not_lemma17_part2_unscaled`): On $n = 2$ with $\Gamma_1^+ = 1, \Gamma_1^- = 0$,
   the double sum equals $\frac{1}{2}$ whereas the unscaled expression
   $(n - 1)\sum_{m=1}^{n-1} m(\Gamma_m^+ + \Gamma_m^-)$ equals $1 \ne \frac{1}{2}$.
4. **Theorem 18(3)** (`not_theorem18_part3_without_imag`): On $n = 2$ with strictly positive active
   decay rates $\Gamma_1^+ = \Gamma_1^- = 1$ ($s = 2 > 0$, $\Phi \ne 0$) and frequency shifts
   $\zeta_1^+ = 2, \zeta_1^- = 0$, the non-dissipative part satisfies
   $\|\Psi\|_{\mathrm{op}} \ge \sqrt{5} > 2 = s$.
5. **Joint intended-domain non-vacuity**
   (`exists_nondegenerate_wclt_asymptoticallyEquivalent_witness`):
   Explicit non-degenerate sequences $\Gamma_m = 2^{-|m|} > 0$ ($m \ne 0$) and
   $\zeta_m = (-1)^m 3^{-|m|} \ne 0$ ($m \ne 0$) in $\ell^1(\mathbb{Z})$ satisfying all hypotheses
   of Theorem 20.

## Source correspondence
- Section 2.3 (Proposition 3), Section 5 (Lemma 17 / `\label{aux}`, Theorem 18 /
  `\label{WCLT-iso}`), and Section 6 (Theorem 20 / `\label{AE-WCLT}`).
-/

@[expose] public section

namespace Papers.arxiv_2305_10514

open scoped BigOperators Matrix ComplexOrder

section KrausRankCounterexample

/-- The $2 \times 2$ depolarizing channel $\Phi(x) = \frac{1}{2}\mathrm{tr}(x) I_2$. -/
noncomputable def depolarizingChannel2 : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun x := ((1 / 2 : ℂ) * x.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  map_add' x y := by simp only [Matrix.trace_add, mul_add, add_smul]
  map_smul' c x := by
    simp only [Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_smul]
    ring_nf

/-- `depolarizingChannel2` is completely positive (`Matrix.IsCompletelyPositive`) via its 4-term
Kraus representation
$\Phi(x) = \sum_{a, b \in \mathrm{Fin}\,2} (\frac{1}{\sqrt{2}} |e_a\rangle\langle e_b|) x
(\frac{1}{\sqrt{2}} |e_a\rangle\langle e_b|)^*$. -/
theorem isCompletelyPositive_depolarizingChannel2 :
    Matrix.IsCompletelyPositive depolarizingChannel2 := by
  let L : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun p ↦
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.single p.1 p.2 (1 : ℂ)
  refine Matrix.isCompletelyPositive_of_eq_sum_mul_conjTranspose L fun x ↦ ?_
  ext i j
  simp only [depolarizingChannel2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.sum_apply, L, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Fintype.sum_prod_type]
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hsingle (a b : Fin 2) :
      (Matrix.single a b (1 : ℂ) * x * (Matrix.single a b (1 : ℂ))ᴴ) i j =
        if i = a ∧ j = a then x b b else 0 := by
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, single_one_apply]
  simp_rw [hsingle, hsq]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    fin_cases i <;> simp <;> ring
  · simp only [hij, ↓reduceIte, mul_zero]
    refine (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_).symm
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) hij
    · simp

/-- `depolarizingChannel2` leaves every cyclic-diagonal subspace $\mathcal{B}_l$
($l \in \mathrm{Fin}\,2$) invariant. -/
theorem depolarizingChannel2_mem_cyclicDiagSubspace (l : Fin 2)
    (x : Matrix (Fin 2) (Fin 2) ℂ) (hx : x ∈ cyclicDiagSubspace 2 l) :
    depolarizingChannel2 x ∈ cyclicDiagSubspace 2 l := by
  rw [mem_cyclicDiagSubspace_iff] at hx ⊢
  intro a b hab
  simp only [depolarizingChannel2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hab_eq : a = b
  · subst hab_eq
    have hl0 : l ≠ 0 := by simpa using hab.symm
    have htr : x.trace = 0 := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact hx i i (by simpa using hl0.symm)
    simp [htr]
  · simp [hab_eq]

/-- There exists a completely positive linear map on $M_2(\mathbb{C})$ preserving every
cyclic-diagonal subspace $\mathcal{B}_l$ that admits no $2$-term Kraus representation
$\Phi(x) = \sum_{l=0}^1 L_l^* x L_l$. -/
theorem exists_cp_cyclicDiagInvariant_not_cyclicShift_kraus :
    ∃ Φ : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.IsCompletelyPositive Φ ∧
      (∀ l : Fin 2, ∀ x ∈ cyclicDiagSubspace 2 l, Φ x ∈ cyclicDiagSubspace 2 l) ∧
      ¬ ∃ L : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
        ∀ x : Matrix (Fin 2) (Fin 2) ℂ, Φ x = ∑ l : Fin 2, (L l)ᴴ * x * L l := by
  refine ⟨depolarizingChannel2, isCompletelyPositive_depolarizingChannel2,
    depolarizingChannel2_mem_cyclicDiagSubspace, ?_⟩
  rintro ⟨L, hL⟩
  have hentry (a b i j : Fin 2) :
      star (L 0 a i) * L 0 b j + star (L 1 a i) * L 1 b j =
        if a = b ∧ i = j then (1 / 2 : ℂ) else 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j)
      (hL (Matrix.single a b (1 : ℂ)))
    simp only [depolarizingChannel2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.sum_apply, mul_single_one_mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two] at h
    have htr : (Matrix.single a b (1 : ℂ)).trace = if a = b then 1 else 0 := by
      simp only [Matrix.trace, Matrix.diag, single_one_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp
    rw [htr] at h
    by_cases hab : a = b <;> by_cases hij : i = j <;> simp_all
  set a0 := L 0 0 0
  set b0 := L 1 0 0
  set a1 := L 0 0 1
  set b1 := L 1 0 1
  set a2 := L 0 1 0
  set b2 := L 1 1 0
  have h00 : star a0 * a0 + star b0 * b0 = (1 / 2 : ℂ) := by simpa using hentry 0 0 0 0
  have h11 : star a1 * a1 + star b1 * b1 = (1 / 2 : ℂ) := by simpa using hentry 0 0 1 1
  have h22 : star a2 * a2 + star b2 * b2 = (1 / 2 : ℂ) := by simpa using hentry 1 1 0 0
  have h01 : star a0 * a1 + star b0 * b1 = 0 := by simpa using hentry 0 0 0 1
  have h10 : star a1 * a0 + star b1 * b0 = 0 := by simpa using hentry 0 0 1 0
  have h02 : star a0 * a2 + star b0 * b2 = 0 := by simpa using hentry 0 1 0 0
  have h12 : star a1 * a2 + star b1 * b2 = 0 := by simpa using hentry 0 1 1 0
  have h02c : star a2 * a0 + star b2 * b0 = 0 := by
    simpa [star_add, star_mul, star_star] using congrArg star h02
  have h12c : star a2 * a1 + star b2 * b1 = 0 := by
    simpa [star_add, star_mul, star_star] using congrArg star h12
  have hdet : (a0 * b1 - b0 * a1) * (star a0 * star b1 - star b0 * star a1) = (1 / 4 : ℂ) := by
    calc (a0 * b1 - b0 * a1) * (star a0 * star b1 - star b0 * star a1)
        = (star a0 * a0 + star b0 * b0) * (star a1 * a1 + star b1 * b1) -
            (star a0 * a1 + star b0 * b1) * (star a1 * a0 + star b1 * b0) := by ring
      _ = (1 / 2 : ℂ) * (1 / 2 : ℂ) - 0 * 0 := by rw [h00, h11, h01, h10]
      _ = (1 / 4 : ℂ) := by ring
  have hlin1 : (a0 * b1 - b0 * a1) * star a2 = 0 := by
    calc (a0 * b1 - b0 * a1) * star a2
        = b1 * (star a2 * a0 + star b2 * b0) - b0 * (star a2 * a1 + star b2 * b1) := by ring
      _ = b1 * 0 - b0 * 0 := by rw [h02c, h12c]
      _ = 0 := by ring
  have hlin2 : (a0 * b1 - b0 * a1) * star b2 = 0 := by
    calc (a0 * b1 - b0 * a1) * star b2
        = a0 * (star a2 * a1 + star b2 * b1) - a1 * (star a2 * a0 + star b2 * b0) := by ring
      _ = a0 * 0 - a1 * 0 := by rw [h12c, h02c]
      _ = 0 := by ring
  have ha2 : a2 = 0 := by
    have h2 : (1 / 4 : ℂ) * star a2 = 0 := by
      calc (1 / 4 : ℂ) * star a2
          = (a0 * b1 - b0 * a1) * (star a0 * star b1 - star b0 * star a1) * star a2 := by rw [hdet]
        _ = ((a0 * b1 - b0 * a1) * star a2) * (star a0 * star b1 - star b0 * star a1) := by ring
        _ = 0 := by rw [hlin1, zero_mul]
    have hstar : star a2 = 0 := by
      rcases mul_eq_zero.mp h2 with h4 | h4
      · norm_num at h4
      · exact h4
    simpa using congrArg star hstar
  have hb2 : b2 = 0 := by
    have h2 : (1 / 4 : ℂ) * star b2 = 0 := by
      calc (1 / 4 : ℂ) * star b2
          = (a0 * b1 - b0 * a1) * (star a0 * star b1 - star b0 * star a1) * star b2 := by rw [hdet]
        _ = ((a0 * b1 - b0 * a1) * star b2) * (star a0 * star b1 - star b0 * star a1) := by ring
        _ = 0 := by rw [hlin2, zero_mul]
    have hstar : star b2 = 0 := by
      rcases mul_eq_zero.mp h2 with h4 | h4
      · norm_num at h4
      · exact h4
    simpa using congrArg star hstar
  rw [ha2, hb2] at h22
  norm_num at h22

end KrausRankCounterexample

section PartialSumAndDriftNormCounterexamples

/-- For $n = 3$ with $\Gamma_1^- = 1$, $\Gamma_2^- = 0$, and $\Gamma_1^+ = \Gamma_2^+ = 0$
($\Gamma_m^\pm \ge 0$ and $s = 1 > 0$), taking $j = 1$ and $k = 1$ gives $s(1) = 1$ and
$s(2) = 1$, so $\frac{s(1) + s(2)}{2} = 1 \not< 1 = s$. -/
theorem not_lemma17_part1_strict_of_nonneg :
    let n : ℕ := 3
    let Γp : ℕ → ℝ := fun _ ↦ 0
    let Γm : ℕ → ℝ := fun m ↦ if m = 1 then 1 else 0
    (∀ m : ℕ, 0 ≤ Γp m) ∧ (∀ m : ℕ, 0 ≤ Γm m) ∧ 0 < wcltRateSum n Γp Γm ∧
      ¬ ((wcltRatePartialSum n Γp Γm 1 + wcltRatePartialSum n Γp Γm (1 + 1)) / 2 <
        wcltRateSum n Γp Γm) := by
  intro n Γp Γm
  refine ⟨fun _ ↦ le_rfl, fun m ↦ by dsimp only [Γm]; split_ifs <;> norm_num, ?_, ?_⟩
  · norm_num [n, Γp, Γm, wcltRateSum_def, Finset.sum_Ico_succ_top]
  · norm_num [n, Γp, Γm, wcltRateSum_def, wcltRatePartialSum_def, Finset.sum_Ico_succ_top]

/-- For $n = 2$, $\Gamma_1^+ = 1$, and $\Gamma_1^- = 0$, the double sum
$\sum_{j=1}^{1} \sum_{k=0}^{0} (s - \frac{s(k) + s(k + j)}{2})$ equals $\frac{1}{2}$, whereas the
unscaled expression $(n - 1) \sum_{m=1}^{n-1} m (\Gamma_m^+ + \Gamma_m^-)$ equals
$1 \ne \frac{1}{2}$. -/
theorem not_lemma17_part2_unscaled :
    let n : ℕ := 2
    let Γp : ℕ → ℝ := fun m ↦ if m = 1 then 1 else 0
    let Γm : ℕ → ℝ := fun _ ↦ 0
    (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
      (wcltRateSum n Γp Γm -
        (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2)) ≠
      ((n - 1 : ℕ) : ℝ) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m) := by
  intro n Γp Γm
  have h := sum_wcltRateSum_sub_avg n Γp Γm
  dsimp only [n, Γp, Γm] at h ⊢
  rw [h]
  norm_num [Finset.sum_Ico_succ_top]

/-- For $n = 2$ with strictly positive active decay rates $\Gamma_1^+ = \Gamma_1^- = 1$ ($s = 2$)
and frequency shifts $\zeta_1^+ = 2$, $\zeta_1^- = 0$, the non-dissipative superoperator $\Psi$
satisfies $\|\Psi\|_{\mathrm{op}} \ge \sqrt{5} > 2 = s$. -/
theorem not_theorem18_part3_without_imag :
    let n : ℕ := 2
    let Γp : ℕ → ℝ := fun m ↦ if m = 1 then 1 else 0
    let Γm : ℕ → ℝ := fun m ↦ if m = 1 then 1 else 0
    let ζp : ℕ → ℝ := fun m ↦ if m = 1 then 2 else 0
    let ζm : ℕ → ℝ := fun _ ↦ 0
    (∀ m : ℕ, 0 ≤ Γp m) ∧ (∀ m : ℕ, 0 ≤ Γm m) ∧
      (∀ m : ℕ, 1 ≤ m → m < n → 0 < Γp m ∧ 0 < Γm m) ∧
      wcltRateSum n Γp Γm <
        Matrix.l2OpNorm (stdSuperopMatrixFin n (wcltNonDissipativeOp n Γp Γm ζp ζm)) := by
  intro n Γp Γm ζp ζm
  refine ⟨fun m ↦ by dsimp only [Γp]; split_ifs <;> norm_num,
    fun m ↦ by dsimp only [Γm]; split_ifs <;> norm_num,
    fun m hm1 hmn ↦ by
      have hm : m = 1 := by dsimp only [n] at hmn; omega
      subst hm; norm_num [Γp, Γm], ?_⟩
  have hs2 : wcltRateSum n Γp Γm = 2 := by
    norm_num [n, Γp, Γm, wcltRateSum_def, Finset.sum_Ico_succ_top]
  rw [hs2]
  rw [stdSuperopMatrixFin_def, Matrix.l2OpNorm_reindex,
    ← Matrix.l2OpNorm_reindex (diagCoordEquiv n).symm (diagCoordEquiv n).symm,
    ← diagSuperopMatrix_eq_reindex, diagSuperopMatrix_wcltNonDissipativeOp]
  let l₁ : DiagIdx n := ⟨1, by simp [n]⟩
  have : Nonempty (DiagIdx n) := ⟨l₁⟩
  rw [l2OpNorm_blockDiagonal']
  have hle_sup :
      Matrix.l2OpNorm (wcltDriftDiagBlock n Γp Γm ζp ζm l₁) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun l : DiagIdx n ↦ Matrix.l2OpNorm (wcltDriftDiagBlock n Γp Γm ζp ζm l)) :=
    Finset.le_sup' (f := fun l : DiagIdx n ↦ Matrix.l2OpNorm (wcltDriftDiagBlock n Γp Γm ζp ζm l))
      (Finset.mem_univ l₁)
  have hsqrt5 : Real.sqrt 5 ≤ Matrix.l2OpNorm (wcltDriftDiagBlock n Γp Γm ζp ζm l₁) := by
    let k₀ : Fin (n - l₁.1.natAbs) := ⟨0, by simp [n, l₁]⟩
    refine le_l2OpNorm_of_sq_ge _ (fun _ ↦ 1) (fun h ↦ by
      have := congrFun h k₀; norm_num at this) ?_
    have huniv : (Finset.univ : Finset (Fin (n - l₁.1.natAbs))) = {k₀} := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext
      have ha : (a : ℕ) < 1 := a.2
      change (a : ℕ) = 0
      omega
    simp only [huniv, Finset.sum_singleton]
    have hentry : wcltDriftDiagBlock n Γp Γm ζp ζm l₁ k₀ k₀ = -(1 + 2 * Complex.I) := by
      simp [wcltDriftDiagBlock_def, n, Γp, Γm, ζp, ζm, l₁, k₀,
        wcltRatePartialSum_def, wcltFreqPartialSum_def]
      ring
    rw [hentry, mul_one, norm_one, one_pow, mul_one, ← Complex.normSq_eq_norm_sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    simp [Complex.normSq_apply]
    norm_num
  have hlt : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

end PartialSumAndDriftNormCounterexamples

section IntendedDomainNonVacuity

/-- The exponentially decaying sequences $\Gamma_m = 2^{-|m|}$ ($m \ne 0$, $\Gamma_0 = 0$) and
$\zeta_m = (-1)^m 3^{-|m|}$ ($m \ne 0$, $\zeta_0 = 0$) lie in $\ell^1(\mathbb{Z})$ with strictly
positive decay rates $\Gamma_m > 0$ and nonzero Lamb shifts $\zeta_m \ne 0$ for every $m \ne 0$,
and satisfy the asymptotic equivalence $\mathcal{L}_T^{(n)} \sim \mathcal{L}_C^{(n)}$. -/
theorem exists_nondegenerate_wclt_asymptoticallyEquivalent_witness :
    ∃ Γ ζ : ℤ → ℝ,
      (∀ m : ℤ, 0 ≤ Γ m) ∧
      (∀ m : ℤ, m ≠ 0 → 0 < Γ m) ∧
      (∀ m : ℤ, m ≠ 0 → ζ m ≠ 0) ∧
      Summable Γ ∧
      Summable (fun m : ℤ ↦ |ζ m|) ∧
      AsymptoticallyEquivalent (d := fun n ↦ n ^ 2)
        (fun n ↦ stdSuperopMatrixFin n
          (wcltGenerator n (fun m ↦ Γ (m : ℤ)) (fun m ↦ Γ (-(m : ℤ)))
            (fun m ↦ ζ (m : ℤ)) (fun m ↦ ζ (-(m : ℤ)))))
        (fun n ↦ stdSuperopMatrixFin n
          (circulantQMSGenerator n
            (grayCirculantCoeffReal
              (wcltDissipativeCoeff (fun m ↦ Γ (m : ℤ)) (fun m ↦ Γ (-(m : ℤ)))) n)
            (wcltRateSum n (fun m ↦ Γ (m : ℤ)) (fun m ↦ Γ (-(m : ℤ)))))) := by
  let Γ : ℤ → ℝ := fun m ↦ if m = 0 then 0 else (1 / 2 : ℝ) ^ m.natAbs
  let ζ : ℤ → ℝ := fun m ↦ if m = 0 then 0 else (-1 : ℝ) ^ m * (1 / 3 : ℝ) ^ m.natAbs
  have hΓ_nonneg : ∀ m : ℤ, 0 ≤ Γ m := by
    intro m; dsimp only [Γ]; split_ifs <;> positivity
  have hΓ_pos : ∀ m : ℤ, m ≠ 0 → 0 < Γ m := by
    intro m hm; dsimp only [Γ]; simp [hm]
  have hζ_ne : ∀ m : ℤ, m ≠ 0 → ζ m ≠ 0 := by
    intro m hm
    dsimp only [ζ]
    simp only [hm, ↓reduceIte]
    exact mul_ne_zero (zpow_ne_zero m (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hΓ_sum : Summable Γ := by
    have hgeom : Summable (fun m : ℤ ↦ (1 / 2 : ℝ) ^ m.natAbs) :=
      Summable.of_nat_of_neg
        (by simpa using summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
        (by simpa [Int.natAbs_neg] using
          summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    refine Summable.of_nonneg_of_le hΓ_nonneg (fun m ↦ ?_) hgeom
    dsimp only [Γ]
    split_ifs
    · positivity
    · exact le_rfl
  have hζ_sum : Summable (fun m : ℤ ↦ |ζ m|) := by
    have hgeom : Summable (fun m : ℤ ↦ (1 / 3 : ℝ) ^ m.natAbs) :=
      Summable.of_nat_of_neg
        (by simpa using summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1))
        (by simpa [Int.natAbs_neg] using
          summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1))
    exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun m ↦ by
        dsimp only [ζ]
        split_ifs
        · simp
        · rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
            abs_of_nonneg (by positivity)])
      hgeom
  exact ⟨Γ, ζ, hΓ_nonneg, hΓ_pos, hζ_ne, hΓ_sum, hζ_sum,
    asymptoticallyEquivalent_wcltGenerator_circulantQMSGenerator hΓ_nonneg hΓ_sum hζ_sum⟩

end IntendedDomainNonVacuity

end Papers.arxiv_2305_10514
end
