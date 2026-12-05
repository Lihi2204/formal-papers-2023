module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Miller S. T. da Silva, "On the
   Extremality of the Tensor Product of Quantum Channels", arXiv:2305.05795 (v1),
   https://arxiv.org/abs/2305.05795. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05795.MainResults

/-!
# Explicit Counterexamples to Extremality of Tensor Products of UCPT Channels

Formalizes the explicit counterexamples at the end of Section 3.3 of `arXiv:2305.05795v1`
(Equations 12–20, citing Ohno 2010 Theorems 2.5 and 2.6):

1. **`ohnoChannel3` ($\varepsilon_3 \in UCPT(\mathbb{C}^3)$, Eqs. 12–15)**: an extreme point of
   $UCPT(\mathbb{C}^3)$ with $4$ linearly independent Kraus operators ($CR(\varepsilon_3) = 4 >
   \sqrt[4]{2} \cdot 3$).
2. **`ohnoChannel4` ($\varepsilon_4 \in UCPT(\mathbb{C}^4)$, Eqs. 16–20)**: an extreme point of
   $UCPT(\mathbb{C}^4)$ with $5$ linearly independent Kraus operators ($CR(\varepsilon_4) = 5 >
   \sqrt[4]{2} \cdot 4$).
3. **Failure of UCPT tensor extremality in dimensions $3$ and $4$**: for every
   $n, m \in \{3, 4\}$, $\varepsilon_n \otimes \varepsilon_m \notin \mathrm{ext}(UCPT(\mathbb{C}^n
   \otimes \mathbb{C}^m))$ (`not_kronecker_ohnoChannel3_ohnoChannel3_mem_extremePoints`,
   `not_kronecker_ohnoChannel3_ohnoChannel4_mem_extremePoints`,
   `not_kronecker_ohnoChannel4_ohnoChannel3_mem_extremePoints`,
   `not_kronecker_ohnoChannel4_ohnoChannel4_mem_extremePoints`).

## Main declarations

- `ohnoKraus3`, `ohnoChannel3CP`, `ohnoChannel3`: the $3 \times 3$ extreme UCPT channel
  $\varepsilon_3$ of Choi rank $4$.
- `ohnoChannel3_mem_ucptEndSet`, `choiRank_ohnoChannel3CP`,
  `ohnoChannel3_mem_extremePoints_ucptEndSet`.
- `ohnoKraus4`, `ohnoChannel4CP`, `ohnoChannel4`: the $4 \times 4$ extreme UCPT channel
  $\varepsilon_4$ of Choi rank $5$.
- `ohnoChannel4_mem_ucptEndSet`, `choiRank_ohnoChannel4CP`,
  `ohnoChannel4_mem_extremePoints_ucptEndSet`.
- `not_kronecker_ohnoChannel3_ohnoChannel3_mem_extremePoints`,
  `not_kronecker_ohnoChannel3_ohnoChannel4_mem_extremePoints`,
  `not_kronecker_ohnoChannel4_ohnoChannel3_mem_extremePoints`,
  `not_kronecker_ohnoChannel4_ohnoChannel4_mem_extremePoints`.

## Source correspondence

Corresponds to
`on_the_extremality_of_the_tensor_product_of_quantum_channels.tex`
(`arXiv:2305.05795v1`), Section 3.3, Equations (12)–(20).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_05795

open scoped CStarAlgebra Matrix ComplexOrder Kronecker

/-! ### Explicit $3 \times 3$ extreme UCPT channel of Choi rank $4$ (Equations 12–15) -/

section Ohno3

/-- Matrix representations of the four Kraus operators $E_0, E_1, E_2, E_3$ of $\varepsilon_3 \in
UCPT(\mathbb{C}^3)$ (Equations 12–15 of `arXiv:2305.05795v1`). -/
def ohnoKraus3Mat (k : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match k, i, j with
    | 0, 0, 0 => 1 / 2
    | 1, 1, 0 => 1 / 2
    | 1, 2, 1 => (Real.sqrt 2 : ℂ) / 2
    | 2, 0, 1 => (Real.sqrt 2 : ℂ) / 2
    | 2, 1, 2 => (Real.sqrt 3 : ℂ) / 2
    | 3, 0, 2 => 1 / 2
    | 3, 2, 0 => (Real.sqrt 2 : ℂ) / 2
    | _, _, _ => 0

/-- The four Kraus operators $E_0, E_1, E_2, E_3 \in \mathrm{End}(\mathbb{C}^3)$ of
$\varepsilon_3$ (Equations 12–15 of `arXiv:2305.05795v1`). -/
def ohnoKraus3 : Fin 4 → CStarMatrix (Fin 3) (Fin 3) ℂ :=
  fun k ↦ CStarMatrix.ofMatrix (ohnoKraus3Mat k)

/-- Completely positive map $\varepsilon_3$ on $3 \times 3$ matrices defined by `ohnoKraus3`. -/
def ohnoChannel3CP : CStarMatrix (Fin 3) (Fin 3) ℂ →CP CStarMatrix (Fin 3) (Fin 3) ℂ :=
  CStarMatrix.schrodingerKrausMap ohnoKraus3

/-- Continuous linear map $\varepsilon_3 \in UCPT(\mathbb{C}^3)$ (Section 3.3 of
`arXiv:2305.05795v1`). -/
def ohnoChannel3 : CStarMatrix (Fin 3) (Fin 3) ℂ →L[ℂ] CStarMatrix (Fin 3) (Fin 3) ℂ :=
  LinearMap.toContinuousLinearMap ohnoChannel3CP.toLinearMap

private lemma sq_sqrt_two_complex : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [sq]
  exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

private lemma sq_sqrt_three_complex : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [sq]
  exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

private lemma sqrt_two_ne_zero_complex : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma sqrt_three_ne_zero_complex : (Real.sqrt 3 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma ofMatrix_symm_schrodingerKrausMap_one {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] (K : ι → Matrix n n ℂ) :
    CStarMatrix.ofMatrix.symm
      (CStarMatrix.schrodingerKrausMap (fun k ↦ CStarMatrix.ofMatrix (K k)) 1) =
    ∑ k : ι, K k * (K k)ᴴ := by
  ext i j
  simp [CStarMatrix.schrodingerKrausMap_apply, CStarMatrix.ofMatrix_symm_apply,
    CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma isTracePreserving_schrodingerKrausMap_ofMatrix_iff {ι n : Type*} [Fintype ι]
    [Fintype n] [DecidableEq n] (K : ι → Matrix n n ℂ) :
    QuantumInformation.IsTracePreserving
      (CStarMatrix.schrodingerKrausMap (fun k ↦ CStarMatrix.ofMatrix (K k))).toLinearMap ↔
    ∑ k : ι, (K k)ᴴ * K k = 1 := by
  rw [QuantumInformation.isTracePreserving_schrodingerKrausMap_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ CStarMatrix.ofMatrix.symm.injective ?_⟩
  · ext i j
    have hij := congrArg (fun M : CStarMatrix n n ℂ ↦ M i j) h
    simpa [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
      CStarMatrix.one_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hij
  · ext i j
    have hij := congrArg (fun M : Matrix n n ℂ ↦ M i j) h
    simpa [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, CStarMatrix.mul_apply,
      CStarMatrix.conjTranspose_apply, CStarMatrix.one_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply] using hij

private lemma ofMatrix_symm_sum_kraus_left {ι n : Type*} [Fintype ι] [Fintype n]
    (K : ι → Matrix n n ℂ) (c : ι × ι → ℂ) :
    CStarMatrix.ofMatrix.symm
      (∑ k : ι, ∑ l : ι,
        c (k, l) • ((CStarMatrix.ofMatrix (K k)).conjTranspose * CStarMatrix.ofMatrix (K l))) =
    ∑ k : ι, ∑ l : ι, c (k, l) • ((K k)ᴴ * K l) := by
  ext i j
  simp [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
    CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul]

private lemma ofMatrix_symm_sum_kraus_right {ι n : Type*} [Fintype ι] [Fintype n]
    (K : ι → Matrix n n ℂ) (c : ι × ι → ℂ) :
    CStarMatrix.ofMatrix.symm
      (∑ k : ι, ∑ l : ι,
        c (k, l) • (CStarMatrix.ofMatrix (K l) * (CStarMatrix.ofMatrix (K k)).conjTranspose)) =
    ∑ k : ι, ∑ l : ι, c (k, l) • (K l * (K k)ᴴ) := by
  ext i j
  simp [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
    CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul]

/-- $\varepsilon_3$ belongs to $UCPT(\mathbb{C}^3)$. -/
theorem ohnoChannel3_mem_ucptEndSet : ohnoChannel3 ∈ ucptEndSet (Fin 3) := by
  have hsq2 := sq_sqrt_two_complex
  have hsq3 := sq_sqrt_three_complex
  refine ⟨⟨ohnoChannel3CP, rfl, ?_⟩, ?_⟩
  · change ohnoChannel3CP 1 = 1
    apply CStarMatrix.ofMatrix.symm.injective
    rw [show ohnoChannel3CP =
      CStarMatrix.schrodingerKrausMap (fun k ↦ CStarMatrix.ofMatrix (ohnoKraus3Mat k)) from rfl,
      ofMatrix_symm_schrodingerKrausMap_one]
    ext i j
    simp only [Matrix.sum_apply, Fin.sum_univ_four, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [ohnoKraus3Mat, Matrix.of_apply, zero_mul, mul_zero, add_zero, zero_add,
        star_zero] <;>
      norm_num [Complex.star_def]
    all_goals simp only [← sq, div_pow]; first | (rw [hsq2]; norm_num) | (rw [hsq3]; norm_num)
  · rw [mem_cptSet_iff_mem_cpSet_and_isTracePreserving]
    refine ⟨⟨ohnoChannel3CP, rfl⟩, ?_⟩
    change QuantumInformation.IsTracePreserving ohnoChannel3CP.toLinearMap
    rw [show ohnoChannel3CP =
      CStarMatrix.schrodingerKrausMap (fun k ↦ CStarMatrix.ofMatrix (ohnoKraus3Mat k)) from rfl,
      isTracePreserving_schrodingerKrausMap_ofMatrix_iff]
    ext i j
    simp only [Matrix.sum_apply, Fin.sum_univ_four, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [ohnoKraus3Mat, Matrix.of_apply, zero_mul, mul_zero, add_zero, zero_add,
        star_zero] <;>
      norm_num [Complex.star_def]
    all_goals simp only [← sq, div_pow]; first | (rw [hsq2]; norm_num) | (rw [hsq3]; norm_num)

/-- The four Kraus operators $(E_0, E_1, E_2, E_3)$ of $\varepsilon_3$ are linearly
independent. -/
theorem linearIndependent_ohnoKraus3 : LinearIndependent ℂ ohnoKraus3 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hentry (i j : Fin 3) :
      (∑ k : Fin 4, c k • ohnoKraus3Mat k) i j = 0 := by
    have h := congrArg (fun M : CStarMatrix (Fin 3) (Fin 3) ℂ ↦ M i j) hc
    simpa [ohnoKraus3, CStarMatrix.sum_apply, CStarMatrix.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, CStarMatrix.zero_apply] using h
  have h00 := hentry 0 0
  have h10 := hentry 1 0
  have h01 := hentry 0 1
  have h02 := hentry 0 2
  simp [Fin.sum_univ_four, Matrix.sum_apply, smul_eq_mul, ohnoKraus3Mat]
    at h00 h10 h01 h02
  intro k
  fin_cases k <;> assumption

/-- The Choi rank of $\varepsilon_3$ is $4$. -/
theorem choiRank_ohnoChannel3CP : choiRank ohnoChannel3CP = 4 :=
  ((card_eq_choiRank_iff_linearIndependent rfl).mpr linearIndependent_ohnoKraus3).symm

/-- $\varepsilon_3$ is an extreme point of $UCPT(\mathbb{C}^3)$ (Ohno 2010, Theorem 2.5). -/
theorem ohnoChannel3_mem_extremePoints_ucptEndSet :
    ohnoChannel3 ∈ (ucptEndSet (Fin 3)).extremePoints ℝ := by
  rw [mem_extremePoints_ucptEndSet_iff ohnoChannel3_mem_ucptEndSet
    linearIndependent_ohnoKraus3 rfl]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hA (i j : Fin 3) :
      (∑ k : Fin 4, ∑ l : Fin 4,
        c (k, l) • ((ohnoKraus3Mat k)ᴴ * ohnoKraus3Mat l)) i j = 0 := by
    have h := congrArg (fun p ↦ CStarMatrix.ofMatrix.symm p.1 i j) hc
    rw [Fintype.sum_prod_type, Prod.fst_sum] at h
    change (CStarMatrix.ofMatrix.symm
      (∑ k : Fin 4, ∑ l : Fin 4,
        c (k, l) • ((CStarMatrix.ofMatrix (ohnoKraus3Mat k)).conjTranspose *
          CStarMatrix.ofMatrix (ohnoKraus3Mat l)))) i j = 0 at h
    rwa [ofMatrix_symm_sum_kraus_left] at h
  have hB (i j : Fin 3) :
      (∑ k : Fin 4, ∑ l : Fin 4,
        c (k, l) • (ohnoKraus3Mat l * (ohnoKraus3Mat k)ᴴ)) i j = 0 := by
    have h := congrArg (fun p ↦ CStarMatrix.ofMatrix.symm p.2 i j) hc
    rw [Fintype.sum_prod_type, Prod.snd_sum] at h
    change (CStarMatrix.ofMatrix.symm
      (∑ k : Fin 4, ∑ l : Fin 4,
        c (k, l) • (CStarMatrix.ofMatrix (ohnoKraus3Mat l) *
          (CStarMatrix.ofMatrix (ohnoKraus3Mat k)).conjTranspose))) i j = 0 at h
    rwa [ofMatrix_symm_sum_kraus_right] at h
  simp only [Matrix.sum_apply, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, smul_eq_mul] at hA hB
  have hA00 := hA 0 0; have hA01 := hA 0 1; have hA02 := hA 0 2
  have hA10 := hA 1 0; have hA11 := hA 1 1; have hA12 := hA 1 2
  have hA20 := hA 2 0; have hA21 := hA 2 1; have hA22 := hA 2 2
  have hB00 := hB 0 0; have hB01 := hB 0 1; have hB02 := hB 0 2
  have hB10 := hB 1 0; have hB11 := hB 1 1; have hB12 := hB 1 2
  have hB20 := hB 2 0; have hB21 := hB 2 1
  simp only [ohnoKraus3Mat, Matrix.of_apply, zero_mul, mul_zero, add_zero, zero_add,
    star_zero, star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_ofReal]
    at hA00 hA01 hA02 hA10 hA11 hA12 hA20 hA21 hA22
      hB00 hB01 hB02 hB10 hB11 hB12 hB20 hB21
  have hne2 := sqrt_two_ne_zero_complex
  have hne3 := sqrt_three_ne_zero_complex
  have hsq2 := sq_sqrt_two_complex
  have hsq3 := sq_sqrt_three_complex
  have hsq6 : ((Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ)) ^ 2 = 6 := by
    rw [mul_pow, hsq2, hsq3]; norm_num
  have h03_12 : c (0, 3) + (Real.sqrt 3 : ℂ) * c (1, 2) = 0 := by linear_combination 4 * hA02
  have h30_12 : (Real.sqrt 2 : ℂ) * c (3, 0) + 2 * c (1, 2) = 0 := by
    have h1 := hB02; simp only [← sq, div_pow, hsq2] at h1; linear_combination 4 * h1
  have h21_30 : (Real.sqrt 3 : ℂ) * c (2, 1) + c (3, 0) = 0 := by linear_combination 4 * hA20
  have h21_03 : 2 * c (2, 1) + (Real.sqrt 2 : ℂ) * c (0, 3) = 0 := by
    have h1 := hB20; simp only [← sq, div_pow, hsq2] at h1; linear_combination 4 * h1
  have eq1 : (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) * c (2, 1) - 2 * c (1, 2) = 0 := by
    linear_combination (Real.sqrt 2 : ℂ) * h21_30 - h30_12
  have eq2 : 2 * c (2, 1) - (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) * c (1, 2) = 0 := by
    linear_combination h21_03 - (Real.sqrt 2 : ℂ) * h03_12
  have hc21 : c (2, 1) = 0 := by
    linear_combination (1 / 2 : ℂ) *
      ((Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) * eq1 - 2 * eq2 - c (2, 1) * hsq6)
  have hc03 : c (0, 3) = 0 := by
    have hm : (Real.sqrt 2 : ℂ) * c (0, 3) = 0 := by linear_combination h21_03 - 2 * hc21
    exact (mul_eq_zero.mp hm).resolve_left hne2
  have hc12 : c (1, 2) = 0 := by
    have hm : (Real.sqrt 3 : ℂ) * c (1, 2) = 0 := by linear_combination h03_12 - hc03
    exact (mul_eq_zero.mp hm).resolve_left hne3
  have hc30 : c (3, 0) = 0 := by
    linear_combination h21_30 - (Real.sqrt 3 : ℂ) * hc21
  have hc31 : c (3, 1) = 0 := by
    have hm : (Real.sqrt 2 : ℂ) * c (3, 1) = 0 := by linear_combination 4 * hB12
    exact (mul_eq_zero.mp hm).resolve_left hne2
  have hc13 : c (1, 3) = 0 := by
    have hm : (Real.sqrt 2 : ℂ) * c (1, 3) = 0 := by linear_combination 4 * hB21
    exact (mul_eq_zero.mp hm).resolve_left hne2
  have hc02 : c (0, 2) = 0 := by
    have hm : (Real.sqrt 2 : ℂ) * c (0, 2) = 0 := by
      linear_combination 4 * hA01 - 2 * hc31 - c (3, 1) * hsq2
    exact (mul_eq_zero.mp hm).resolve_left hne2
  have hc20 : c (2, 0) = 0 := by
    have hm : (Real.sqrt 2 : ℂ) * c (2, 0) = 0 := by
      linear_combination 4 * hA10 - 2 * hc13 - c (1, 3) * hsq2
    exact (mul_eq_zero.mp hm).resolve_left hne2
  have hc23 : c (2, 3) = 0 := by
    have hm : (Real.sqrt 2 : ℂ) * c (2, 3) = 0 := by linear_combination 4 * hA12
    exact (mul_eq_zero.mp hm).resolve_left hne2
  have hc32 : c (3, 2) = 0 := by
    have hm : (Real.sqrt 2 : ℂ) * c (3, 2) = 0 := by linear_combination 4 * hA21
    exact (mul_eq_zero.mp hm).resolve_left hne2
  have hc10 : c (1, 0) = 0 := by
    linear_combination 4 * hB01 - (Real.sqrt 3 : ℂ) * hc23
  have hc01 : c (0, 1) = 0 := by
    linear_combination 4 * hB10 - (Real.sqrt 3 : ℂ) * hc32
  have hA11' := hA11; have hB11' := hB11
  simp only [← sq, div_pow, hsq2, hsq3] at hA11' hB11'
  have hc11 : c (1, 1) = 0 := by
    linear_combination 3 * hA11' - 2 * hB11'
  have hc22 : c (2, 2) = 0 := by
    linear_combination 2 * hB11' - hA11'
  have hc33 : c (3, 3) = 0 := by
    have h1 := hA22
    simp only [← sq, div_pow, hsq3, hc22] at h1
    linear_combination 4 * h1
  have hc00 : c (0, 0) = 0 := by
    have h1 := hA00
    simp only [← sq, div_pow, hsq2, hc11, hc33] at h1
    linear_combination 4 * h1
  rintro ⟨k, l⟩
  fin_cases k <;> fin_cases l <;> assumption

end Ohno3

/-! ### Explicit $4 \times 4$ extreme UCPT channel of Choi rank $5$ (Equations 16–20) -/

section Ohno4

/-- Matrix representations of the five Kraus operators $F_0, F_1, F_2, F_3, F_4$ of $\varepsilon_4
\in UCPT(\mathbb{C}^4)$ (Equations 16–20 of `arXiv:2305.05795v1`). -/
def ohnoKraus4Mat (k : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match k, i, j with
    | 0, 1, 2 => 1 / 2
    | 0, 2, 0 => 1 / 2
    | 1, 2, 3 => (Real.sqrt 2 : ℂ) / 2
    | 1, 3, 1 => (Real.sqrt 2 : ℂ) / 2
    | 2, 0, 2 => (Real.sqrt 3 : ℂ) / 2
    | 2, 3, 0 => (Real.sqrt 2 : ℂ) / 2
    | 3, 0, 1 => 1 / 2
    | 3, 1, 3 => (Real.sqrt 2 : ℂ) / 2
    | 4, 1, 0 => 1 / 2
    | 4, 2, 1 => 1 / 2
    | _, _, _ => 0

/-- The five Kraus operators $F_0, F_1, F_2, F_3, F_4 \in \mathrm{End}(\mathbb{C}^4)$ of
$\varepsilon_4$ (Equations 16–20 of `arXiv:2305.05795v1`). -/
def ohnoKraus4 : Fin 5 → CStarMatrix (Fin 4) (Fin 4) ℂ :=
  fun k ↦ CStarMatrix.ofMatrix (ohnoKraus4Mat k)

/-- Completely positive map $\varepsilon_4$ on $4 \times 4$ matrices defined by `ohnoKraus4`. -/
def ohnoChannel4CP : CStarMatrix (Fin 4) (Fin 4) ℂ →CP CStarMatrix (Fin 4) (Fin 4) ℂ :=
  CStarMatrix.schrodingerKrausMap ohnoKraus4

/-- Continuous linear map $\varepsilon_4 \in UCPT(\mathbb{C}^4)$ (Section 3.3 of
`arXiv:2305.05795v1`). -/
def ohnoChannel4 : CStarMatrix (Fin 4) (Fin 4) ℂ →L[ℂ] CStarMatrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toContinuousLinearMap ohnoChannel4CP.toLinearMap

private lemma ohnoChannel4_unital_entry_goal (i j : Fin 4)
    (h : ohnoKraus4Mat 0 i 0 * star (ohnoKraus4Mat 0 j 0) +
        ohnoKraus4Mat 0 i 1 * star (ohnoKraus4Mat 0 j 1) +
        ohnoKraus4Mat 0 i 2 * star (ohnoKraus4Mat 0 j 2) +
        ohnoKraus4Mat 0 i 3 * star (ohnoKraus4Mat 0 j 3) +
      (ohnoKraus4Mat 1 i 0 * star (ohnoKraus4Mat 1 j 0) +
        ohnoKraus4Mat 1 i 1 * star (ohnoKraus4Mat 1 j 1) +
        ohnoKraus4Mat 1 i 2 * star (ohnoKraus4Mat 1 j 2) +
        ohnoKraus4Mat 1 i 3 * star (ohnoKraus4Mat 1 j 3)) +
      (ohnoKraus4Mat 2 i 0 * star (ohnoKraus4Mat 2 j 0) +
        ohnoKraus4Mat 2 i 1 * star (ohnoKraus4Mat 2 j 1) +
        ohnoKraus4Mat 2 i 2 * star (ohnoKraus4Mat 2 j 2) +
        ohnoKraus4Mat 2 i 3 * star (ohnoKraus4Mat 2 j 3)) +
      (ohnoKraus4Mat 3 i 0 * star (ohnoKraus4Mat 3 j 0) +
        ohnoKraus4Mat 3 i 1 * star (ohnoKraus4Mat 3 j 1) +
        ohnoKraus4Mat 3 i 2 * star (ohnoKraus4Mat 3 j 2) +
        ohnoKraus4Mat 3 i 3 * star (ohnoKraus4Mat 3 j 3)) +
      (ohnoKraus4Mat 4 i 0 * star (ohnoKraus4Mat 4 j 0) +
        ohnoKraus4Mat 4 i 1 * star (ohnoKraus4Mat 4 j 1) +
        ohnoKraus4Mat 4 i 2 * star (ohnoKraus4Mat 4 j 2) +
        ohnoKraus4Mat 4 i 3 * star (ohnoKraus4Mat 4 j 3)) =
      if i = j then 1 else 0) :
    (∑ k : Fin 5, ohnoKraus4Mat k * (ohnoKraus4Mat k)ᴴ) i j =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := by
  simp only [Matrix.sum_apply, Fin.sum_univ_five, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.conjTranspose_apply, Matrix.one_apply]
  exact h

private lemma ohnoChannel4_unital_entry_top (i : Fin 4) (hi : i = 0 ∨ i = 1) (j : Fin 4) :
    (∑ k : Fin 5, ohnoKraus4Mat k * (ohnoKraus4Mat k)ᴴ) i j =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := by
  have hsq2 := sq_sqrt_two_complex; have hsq3 := sq_sqrt_three_complex
  apply ohnoChannel4_unital_entry_goal
  rcases hi with rfl | rfl <;> fin_cases j <;> simp only [ohnoKraus4Mat, Matrix.of_apply,
    zero_mul, mul_zero, add_zero, zero_add, star_zero] <;> norm_num [Complex.star_def] <;>
    simp only [← sq, div_pow] <;> first | (rw [hsq2]; norm_num) | (rw [hsq3]; norm_num)

private lemma ohnoChannel4_unital_entry_bot (i : Fin 4) (hi : i = 2 ∨ i = 3) (j : Fin 4) :
    (∑ k : Fin 5, ohnoKraus4Mat k * (ohnoKraus4Mat k)ᴴ) i j =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := by
  have hsq2 := sq_sqrt_two_complex
  apply ohnoChannel4_unital_entry_goal
  rcases hi with rfl | rfl <;> fin_cases j <;> simp only [ohnoKraus4Mat, Matrix.of_apply,
    zero_mul, mul_zero, add_zero, zero_add, star_zero] <;> norm_num [Complex.star_def] <;>
    simp only [← sq, div_pow] <;> rw [hsq2] <;> norm_num

private lemma ohnoChannel4_unital_matrix :
    ∑ k : Fin 5, ohnoKraus4Mat k * (ohnoKraus4Mat k)ᴴ = 1 := by
  ext i j
  fin_cases i
  · exact ohnoChannel4_unital_entry_top 0 (Or.inl rfl) j
  · exact ohnoChannel4_unital_entry_top 1 (Or.inr rfl) j
  · exact ohnoChannel4_unital_entry_bot 2 (Or.inl rfl) j
  · exact ohnoChannel4_unital_entry_bot 3 (Or.inr rfl) j

private lemma ohnoChannel4_tp_entry_goal (i j : Fin 4)
    (h : star (ohnoKraus4Mat 0 0 i) * ohnoKraus4Mat 0 0 j +
        star (ohnoKraus4Mat 0 1 i) * ohnoKraus4Mat 0 1 j +
        star (ohnoKraus4Mat 0 2 i) * ohnoKraus4Mat 0 2 j +
        star (ohnoKraus4Mat 0 3 i) * ohnoKraus4Mat 0 3 j +
      (star (ohnoKraus4Mat 1 0 i) * ohnoKraus4Mat 1 0 j +
        star (ohnoKraus4Mat 1 1 i) * ohnoKraus4Mat 1 1 j +
        star (ohnoKraus4Mat 1 2 i) * ohnoKraus4Mat 1 2 j +
        star (ohnoKraus4Mat 1 3 i) * ohnoKraus4Mat 1 3 j) +
      (star (ohnoKraus4Mat 2 0 i) * ohnoKraus4Mat 2 0 j +
        star (ohnoKraus4Mat 2 1 i) * ohnoKraus4Mat 2 1 j +
        star (ohnoKraus4Mat 2 2 i) * ohnoKraus4Mat 2 2 j +
        star (ohnoKraus4Mat 2 3 i) * ohnoKraus4Mat 2 3 j) +
      (star (ohnoKraus4Mat 3 0 i) * ohnoKraus4Mat 3 0 j +
        star (ohnoKraus4Mat 3 1 i) * ohnoKraus4Mat 3 1 j +
        star (ohnoKraus4Mat 3 2 i) * ohnoKraus4Mat 3 2 j +
        star (ohnoKraus4Mat 3 3 i) * ohnoKraus4Mat 3 3 j) +
      (star (ohnoKraus4Mat 4 0 i) * ohnoKraus4Mat 4 0 j +
        star (ohnoKraus4Mat 4 1 i) * ohnoKraus4Mat 4 1 j +
        star (ohnoKraus4Mat 4 2 i) * ohnoKraus4Mat 4 2 j +
        star (ohnoKraus4Mat 4 3 i) * ohnoKraus4Mat 4 3 j) =
      if i = j then 1 else 0) :
    (∑ k : Fin 5, (ohnoKraus4Mat k)ᴴ * ohnoKraus4Mat k) i j =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := by
  simp only [Matrix.sum_apply, Fin.sum_univ_five, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.conjTranspose_apply, Matrix.one_apply]
  exact h

private lemma ohnoChannel4_tp_entry_top (i : Fin 4) (hi : i = 0 ∨ i = 1) (j : Fin 4) :
    (∑ k : Fin 5, (ohnoKraus4Mat k)ᴴ * ohnoKraus4Mat k) i j =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := by
  have hsq2 := sq_sqrt_two_complex
  apply ohnoChannel4_tp_entry_goal
  rcases hi with rfl | rfl <;> fin_cases j <;> simp only [ohnoKraus4Mat, Matrix.of_apply,
    zero_mul, mul_zero, add_zero, zero_add, star_zero] <;> norm_num [Complex.star_def] <;>
    simp only [← sq, div_pow] <;> rw [hsq2] <;> norm_num

private lemma ohnoChannel4_tp_entry_bot (i : Fin 4) (hi : i = 2 ∨ i = 3) (j : Fin 4) :
    (∑ k : Fin 5, (ohnoKraus4Mat k)ᴴ * ohnoKraus4Mat k) i j =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := by
  have hsq2 := sq_sqrt_two_complex; have hsq3 := sq_sqrt_three_complex
  apply ohnoChannel4_tp_entry_goal
  rcases hi with rfl | rfl <;> fin_cases j <;> simp only [ohnoKraus4Mat, Matrix.of_apply,
    zero_mul, mul_zero, add_zero, zero_add, star_zero] <;> norm_num [Complex.star_def] <;>
    simp only [← sq, div_pow] <;> first | (rw [hsq2]; norm_num) | (rw [hsq3]; norm_num)

private lemma ohnoChannel4_tp_matrix :
    ∑ k : Fin 5, (ohnoKraus4Mat k)ᴴ * ohnoKraus4Mat k = 1 := by
  ext i j
  fin_cases i
  · exact ohnoChannel4_tp_entry_top 0 (Or.inl rfl) j
  · exact ohnoChannel4_tp_entry_top 1 (Or.inr rfl) j
  · exact ohnoChannel4_tp_entry_bot 2 (Or.inl rfl) j
  · exact ohnoChannel4_tp_entry_bot 3 (Or.inr rfl) j

/-- $\varepsilon_4$ belongs to $UCPT(\mathbb{C}^4)$. -/
theorem ohnoChannel4_mem_ucptEndSet : ohnoChannel4 ∈ ucptEndSet (Fin 4) := by
  refine ⟨⟨ohnoChannel4CP, rfl, ?_⟩, ?_⟩
  · change ohnoChannel4CP 1 = 1
    apply CStarMatrix.ofMatrix.symm.injective
    rw [show ohnoChannel4CP =
      CStarMatrix.schrodingerKrausMap (fun k ↦ CStarMatrix.ofMatrix (ohnoKraus4Mat k)) from rfl,
      ofMatrix_symm_schrodingerKrausMap_one, ohnoChannel4_unital_matrix]
    ext i j
    simp [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.one_apply, Matrix.one_apply]
  · rw [mem_cptSet_iff_mem_cpSet_and_isTracePreserving]
    refine ⟨⟨ohnoChannel4CP, rfl⟩, ?_⟩
    change QuantumInformation.IsTracePreserving ohnoChannel4CP.toLinearMap
    rw [show ohnoChannel4CP =
      CStarMatrix.schrodingerKrausMap (fun k ↦ CStarMatrix.ofMatrix (ohnoKraus4Mat k)) from rfl,
      isTracePreserving_schrodingerKrausMap_ofMatrix_iff]
    exact ohnoChannel4_tp_matrix

/-- The five Kraus operators $(F_0, F_1, F_2, F_3, F_4)$ of $\varepsilon_4$ are linearly
independent. -/
theorem linearIndependent_ohnoKraus4 : LinearIndependent ℂ ohnoKraus4 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hentry (i j : Fin 4) :
      (∑ k : Fin 5, c k • ohnoKraus4Mat k) i j = 0 := by
    have h := congrArg (fun M : CStarMatrix (Fin 4) (Fin 4) ℂ ↦ M i j) hc
    simpa [ohnoKraus4, CStarMatrix.sum_apply, CStarMatrix.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, CStarMatrix.zero_apply] using h
  have h12 := hentry 1 2
  have h23 := hentry 2 3
  have h02 := hentry 0 2
  have h01 := hentry 0 1
  have h10 := hentry 1 0
  simp [Fin.sum_univ_five, Matrix.sum_apply, smul_eq_mul, ohnoKraus4Mat]
    at h12 h23 h02 h01 h10
  intro k
  fin_cases k <;> assumption

/-- The Choi rank of $\varepsilon_4$ is $5$. -/
theorem choiRank_ohnoChannel4CP : choiRank ohnoChannel4CP = 5 :=
  ((card_eq_choiRank_iff_linearIndependent rfl).mpr linearIndependent_ohnoKraus4).symm

private lemma ohnoKraus4_offDiag_B (c : Fin 5 × Fin 5 → ℂ)
    (hB : ∀ i j : Fin 4,
      (∑ k : Fin 5, ∑ l : Fin 5, c (k, l) • (ohnoKraus4Mat l * (ohnoKraus4Mat k)ᴴ)) i j = 0) :
    c (4, 3) = 0 ∧ c (3, 4) = 0 ∧ c (4, 2) = 0 ∧ c (2, 4) = 0 := by
  have hB02 := hB 0 2; have hB20 := hB 2 0; have hB31 := hB 3 1; have hB13 := hB 1 3
  simp only [Matrix.sum_apply, Fin.sum_univ_five, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, smul_eq_mul]
    at hB02 hB20 hB31 hB13
  simp only [ohnoKraus4Mat, Matrix.of_apply, zero_mul, mul_zero, add_zero, zero_add,
    star_zero, star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_ofReal]
    at hB02 hB20 hB31 hB13
  have hne2 := sqrt_two_ne_zero_complex
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination 4 * hB02
  · linear_combination 4 * hB20
  · have hm : (Real.sqrt 2 : ℂ) * c (4, 2) = 0 := by linear_combination 4 * hB31
    exact (mul_eq_zero.mp hm).resolve_left hne2
  · have hm : (Real.sqrt 2 : ℂ) * c (2, 4) = 0 := by linear_combination 4 * hB13
    exact (mul_eq_zero.mp hm).resolve_left hne2

private lemma ohnoKraus4_offDiag_A (c : Fin 5 × Fin 5 → ℂ)
    (hA : ∀ i j : Fin 4,
      (∑ k : Fin 5, ∑ l : Fin 5, c (k, l) • ((ohnoKraus4Mat k)ᴴ * ohnoKraus4Mat l)) i j = 0)
    (hc43 : c (4, 3) = 0) (hc34 : c (3, 4) = 0) :
    c (0, 1) = 0 ∧ c (1, 0) = 0 ∧ c (0, 4) = 0 ∧ c (2, 3) = 0 := by
  have hA03 := hA 0 3; have hA30 := hA 3 0; have hA20 := hA 2 0; have hA21 := hA 2 1
  simp only [Matrix.sum_apply, Fin.sum_univ_five, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, smul_eq_mul]
    at hA03 hA30 hA20 hA21
  simp only [ohnoKraus4Mat, Matrix.of_apply, zero_mul, mul_zero, add_zero, zero_add,
    star_zero, star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_ofReal]
    at hA03 hA30 hA20 hA21
  have hne2 := sqrt_two_ne_zero_complex
  have hne3 := sqrt_three_ne_zero_complex
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm : (Real.sqrt 2 : ℂ) * c (0, 1) = 0 := by
      linear_combination 4 * hA03 - (Real.sqrt 2 : ℂ) * hc43
    exact (mul_eq_zero.mp hm).resolve_left hne2
  · have hm : (Real.sqrt 2 : ℂ) * c (1, 0) = 0 := by
      linear_combination 4 * hA30 - (Real.sqrt 2 : ℂ) * hc34
    exact (mul_eq_zero.mp hm).resolve_left hne2
  · linear_combination 4 * hA20
  · have hm : (Real.sqrt 3 : ℂ) * c (2, 3) = 0 := by linear_combination 4 * hA21
    exact (mul_eq_zero.mp hm).resolve_left hne3

private lemma ohnoKraus4_offDiag_mid (c : Fin 5 × Fin 5 → ℂ)
    (hA : ∀ i j : Fin 4,
      (∑ k : Fin 5, ∑ l : Fin 5, c (k, l) • ((ohnoKraus4Mat k)ᴴ * ohnoKraus4Mat l)) i j = 0)
    (hB : ∀ i j : Fin 4,
      (∑ k : Fin 5, ∑ l : Fin 5, c (k, l) • (ohnoKraus4Mat l * (ohnoKraus4Mat k)ᴴ)) i j = 0) :
    c (4, 1) = 0 ∧ c (1, 3) = 0 ∧ c (1, 4) = 0 ∧
    c (3, 1) = 0 ∧ c (2, 1) = 0 ∧ c (1, 2) = 0 ∧ c (4, 0) = 0 := by
  obtain ⟨hc43, hc34, _, _⟩ := ohnoKraus4_offDiag_B c hB
  obtain ⟨_, _, hc04, _⟩ := ohnoKraus4_offDiag_A c hA hc43 hc34
  have hA01 := hA 0 1; have hA10 := hA 1 0; have hA13 := hA 1 3; have hA31 := hA 3 1
  have hB12 := hB 1 2; have hB30 := hB 3 0; have hB21 := hB 2 1
  simp only [Matrix.sum_apply, Fin.sum_univ_five, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, smul_eq_mul]
    at hA01 hA10 hA13 hA31 hB12 hB30 hB21
  simp only [ohnoKraus4Mat, Matrix.of_apply, zero_mul, mul_zero, add_zero, zero_add,
    star_zero, star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_ofReal]
    at hA01 hA10 hA13 hA31 hB12 hB30 hB21
  have hne2 := sqrt_two_ne_zero_complex
  have hsq2 := sq_sqrt_two_complex
  have hc41 : c (4, 1) = 0 := by
    have hm : (Real.sqrt 2 : ℂ) * c (4, 1) = 0 := by linear_combination 4 * hA13
    exact (mul_eq_zero.mp hm).resolve_left hne2
  have hc13 : c (1, 3) = 0 := by
    linear_combination 2 * hB12 - (1 / 2 : ℂ) * hc04 - (1 / 2 : ℂ) * c (1, 3) * hsq2
  have hc14 : c (1, 4) = 0 := by
    have hm : (Real.sqrt 2 : ℂ) * c (1, 4) = 0 := by linear_combination 4 * hA31
    exact (mul_eq_zero.mp hm).resolve_left hne2
  have hc31 : c (3, 1) = 0 := by
    have hm : (Real.sqrt 2 : ℂ) * c (3, 1) = 0 := by linear_combination 4 * hB30
    exact (mul_eq_zero.mp hm).resolve_left hne2
  have hc21 : c (2, 1) = 0 := by
    linear_combination 2 * hA01 - (1 / 2 : ℂ) * hc04 - (1 / 2 : ℂ) * c (2, 1) * hsq2
  have hc40 : c (4, 0) = 0 := by
    linear_combination 4 * hB21 - 2 * hc31 - c (3, 1) * hsq2
  have hc12 : c (1, 2) = 0 := by
    linear_combination 2 * hA10 - (1 / 2 : ℂ) * hc40 - (1 / 2 : ℂ) * c (1, 2) * hsq2
  exact ⟨hc41, hc13, hc14, hc31, hc21, hc12, hc40⟩

private lemma ohnoKraus4_offDiag_eq_zero (c : Fin 5 × Fin 5 → ℂ)
    (hA : ∀ i j : Fin 4,
      (∑ k : Fin 5, ∑ l : Fin 5, c (k, l) • ((ohnoKraus4Mat k)ᴴ * ohnoKraus4Mat l)) i j = 0)
    (hB : ∀ i j : Fin 4,
      (∑ k : Fin 5, ∑ l : Fin 5, c (k, l) • (ohnoKraus4Mat l * (ohnoKraus4Mat k)ᴴ)) i j = 0) :
    ∀ k l : Fin 5, k ≠ l → c (k, l) = 0 := by
  obtain ⟨hc43, hc34, hc42, hc24⟩ := ohnoKraus4_offDiag_B c hB
  obtain ⟨hc01, hc10, hc04, hc23⟩ := ohnoKraus4_offDiag_A c hA hc43 hc34
  obtain ⟨hc41, hc13, hc14, hc31, hc21, hc12, hc40⟩ := ohnoKraus4_offDiag_mid c hA hB
  have hA12 := hA 1 2; have hA23 := hA 2 3; have hA32 := hA 3 2
  have hB01 := hB 0 1; have hB10 := hB 1 0
  simp only [Matrix.sum_apply, Fin.sum_univ_five, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, smul_eq_mul]
    at hA12 hA23 hA32 hB01 hB10
  simp only [ohnoKraus4Mat, Matrix.of_apply, zero_mul, mul_zero, add_zero, zero_add,
    star_zero, star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_ofReal]
    at hA12 hA23 hA32 hB01 hB10
  have hne2 := sqrt_two_ne_zero_complex
  have hne3 := sqrt_three_ne_zero_complex
  have hc32 : c (3, 2) = 0 := by
    have hm : (Real.sqrt 3 : ℂ) * c (3, 2) = 0 := by linear_combination 4 * hA12
    exact (mul_eq_zero.mp hm).resolve_left hne3
  have hc03 : c (0, 3) = 0 := by
    have hm : (Real.sqrt 2 : ℂ) * c (0, 3) = 0 := by linear_combination 4 * hA23
    exact (mul_eq_zero.mp hm).resolve_left hne2
  have hc30 : c (3, 0) = 0 := by
    have hm : (Real.sqrt 2 : ℂ) * c (3, 0) = 0 := by linear_combination 4 * hA32
    exact (mul_eq_zero.mp hm).resolve_left hne2
  have hc02 : c (0, 2) = 0 := by
    have hm : (Real.sqrt 3 : ℂ) * c (0, 2) = 0 := by linear_combination 4 * hB01
    exact (mul_eq_zero.mp hm).resolve_left hne3
  have hc20 : c (2, 0) = 0 := by
    have hm : (Real.sqrt 3 : ℂ) * c (2, 0) = 0 := by linear_combination 4 * hB10
    exact (mul_eq_zero.mp hm).resolve_left hne3
  intro k l hne
  fin_cases k <;> fin_cases l <;> first | exact (hne rfl).elim | assumption

private lemma ohnoKraus4_diag_eq_zero (c : Fin 5 × Fin 5 → ℂ)
    (hA : ∀ i j : Fin 4,
      (∑ k : Fin 5, ∑ l : Fin 5, c (k, l) • ((ohnoKraus4Mat k)ᴴ * ohnoKraus4Mat l)) i j = 0)
    (hB : ∀ i j : Fin 4,
      (∑ k : Fin 5, ∑ l : Fin 5, c (k, l) • (ohnoKraus4Mat l * (ohnoKraus4Mat k)ᴴ)) i j = 0) :
    ∀ k : Fin 5, c (k, k) = 0 := by
  have hA00 := hA 0 0; have hA22 := hA 2 2; have hA33 := hA 3 3
  have hB00 := hB 0 0; have hB33 := hB 3 3
  simp only [Matrix.sum_apply, Fin.sum_univ_five, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, smul_eq_mul]
    at hA00 hA22 hA33 hB00 hB33
  simp only [ohnoKraus4Mat, Matrix.of_apply, zero_mul, mul_zero, add_zero, zero_add,
    star_zero, star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_ofReal]
    at hA00 hA22 hA33 hB00 hB33
  have hsq2 := sq_sqrt_two_complex
  have hsq3 := sq_sqrt_three_complex
  have hc22 : c (2, 2) = 0 := by
    linear_combination hB00 + (1 / 2 : ℂ) * hB33 - (1 / 2 : ℂ) * hA33 -
      c (2, 2) * (1 / 8 : ℂ) * hsq2 - c (2, 2) * (1 / 4 : ℂ) * hsq3 +
      c (3, 3) * (1 / 8 : ℂ) * hsq2
  have hc00 : c (0, 0) = 0 := by
    linear_combination 4 * hA22 - 3 * hc22 - c (2, 2) * hsq3
  have hc33 : c (3, 3) = 0 := by
    linear_combination 4 * hB00 - 3 * hc22 - c (2, 2) * hsq3
  have hc11 : c (1, 1) = 0 := by
    linear_combination 2 * hB33 - hc22 - (c (1, 1) + c (2, 2)) * (1 / 2 : ℂ) * hsq2
  have hc44 : c (4, 4) = 0 := by
    linear_combination 4 * hA00 - hc00 - 2 * hc22 - c (2, 2) * hsq2
  intro k
  fin_cases k <;> assumption

/-- $\varepsilon_4$ is an extreme point of $UCPT(\mathbb{C}^4)$ (Ohno 2010, Theorem 2.6). -/
theorem ohnoChannel4_mem_extremePoints_ucptEndSet :
    ohnoChannel4 ∈ (ucptEndSet (Fin 4)).extremePoints ℝ := by
  rw [mem_extremePoints_ucptEndSet_iff ohnoChannel4_mem_ucptEndSet
    linearIndependent_ohnoKraus4 (by unfold ohnoChannel4 ohnoChannel4CP; rfl)]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hA (i j : Fin 4) :
      (∑ k : Fin 5, ∑ l : Fin 5,
        c (k, l) • ((ohnoKraus4Mat k)ᴴ * ohnoKraus4Mat l)) i j = 0 := by
    have h := congrArg (fun p ↦ CStarMatrix.ofMatrix.symm p.1 i j) hc
    rw [Fintype.sum_prod_type, Prod.fst_sum] at h
    change (CStarMatrix.ofMatrix.symm
      (∑ k : Fin 5, ∑ l : Fin 5,
        c (k, l) • ((CStarMatrix.ofMatrix (ohnoKraus4Mat k)).conjTranspose *
          CStarMatrix.ofMatrix (ohnoKraus4Mat l)))) i j = 0 at h
    rwa [ofMatrix_symm_sum_kraus_left] at h
  have hB (i j : Fin 4) :
      (∑ k : Fin 5, ∑ l : Fin 5,
        c (k, l) • (ohnoKraus4Mat l * (ohnoKraus4Mat k)ᴴ)) i j = 0 := by
    have h := congrArg (fun p ↦ CStarMatrix.ofMatrix.symm p.2 i j) hc
    rw [Fintype.sum_prod_type, Prod.snd_sum] at h
    change (CStarMatrix.ofMatrix.symm
      (∑ k : Fin 5, ∑ l : Fin 5,
        c (k, l) • (CStarMatrix.ofMatrix (ohnoKraus4Mat l) *
          (CStarMatrix.ofMatrix (ohnoKraus4Mat k)).conjTranspose))) i j = 0 at h
    rwa [ofMatrix_symm_sum_kraus_right] at h
  have hoff := ohnoKraus4_offDiag_eq_zero c hA hB
  have hdiag := ohnoKraus4_diag_eq_zero c hA hB
  rintro ⟨k, l⟩
  by_cases hkl : k = l
  · subst hkl
    exact hdiag k
  · exact hoff k l hkl

end Ohno4

/-! ### Non-extremality of $\varepsilon_n \otimes \varepsilon_m$ for $n, m \in \{3, 4\}$ -/

section Counterexamples

/-- $\sqrt[4]{2} \cdot 3 < 4 = CR(\varepsilon_3)$. -/
theorem rpow_quarter_two_mul_three_lt_choiRank :
    (2 : ℝ) ^ ((1 : ℝ) / 4) * Fintype.card (Fin 3) <
      ((choiRank (n := Fin 3) (k := Fin 3) ohnoChannel3CP : ℕ) : ℝ) := by
  rw [choiRank_ohnoChannel3CP]
  simp only [Fintype.card_fin]
  norm_num
  have hpow4 : ((2 : ℝ) ^ ((1 : ℝ) / 4) * 3) ^ 4 = 162 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  by_contra hle
  push Not at hle
  have h4 := pow_le_pow_left₀ (by positivity) hle 4
  linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]

/-- $\sqrt[4]{2} \cdot 4 < 5 = CR(\varepsilon_4)$. -/
theorem rpow_quarter_two_mul_four_lt_choiRank :
    (2 : ℝ) ^ ((1 : ℝ) / 4) * Fintype.card (Fin 4) <
      ((choiRank (n := Fin 4) (k := Fin 4) ohnoChannel4CP : ℕ) : ℝ) := by
  rw [choiRank_ohnoChannel4CP]
  simp only [Fintype.card_fin]
  norm_num
  have hpow4 : ((2 : ℝ) ^ ((1 : ℝ) / 4) * 4) ^ 4 = 512 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  by_contra hle
  push Not at hle
  have h4 := pow_le_pow_left₀ (by positivity) hle 4
  linarith [show (5 : ℝ) ^ 4 = 625 by norm_num]

/-- Section 3.3 counterexample (`n = 3, m = 3`): $\varepsilon_3 \otimes \varepsilon_3$ is not an
extreme point of $UCPT(\mathbb{C}^3 \otimes \mathbb{C}^3)$, even though $\varepsilon_3$ is
extreme in $UCPT(\mathbb{C}^3)$. -/
theorem not_kronecker_ohnoChannel3_ohnoChannel3_mem_extremePoints :
    kroneckerCLM ohnoChannel3 ohnoChannel3 ∉
      (ucptEndSet (Fin 3 × Fin 3)).extremePoints ℝ :=
  (not_kronecker_mem_extremePoints_ucptEndSet_of_rpow_lt_choiRank
    (φ := ohnoChannel3CP) (ψ := ohnoChannel3CP) rfl rfl
    rpow_quarter_two_mul_three_lt_choiRank rpow_quarter_two_mul_three_lt_choiRank).2

/-- Section 3.3 counterexample (`n = 3, m = 4`): $\varepsilon_3 \otimes \varepsilon_4$ is not an
extreme point of $UCPT(\mathbb{C}^3 \otimes \mathbb{C}^4)$. -/
theorem not_kronecker_ohnoChannel3_ohnoChannel4_mem_extremePoints :
    kroneckerCLM ohnoChannel3 ohnoChannel4 ∉
      (ucptEndSet (Fin 3 × Fin 4)).extremePoints ℝ :=
  (not_kronecker_mem_extremePoints_ucptEndSet_of_rpow_lt_choiRank
    (φ := ohnoChannel3CP) (ψ := ohnoChannel4CP) rfl rfl
    rpow_quarter_two_mul_three_lt_choiRank rpow_quarter_two_mul_four_lt_choiRank).2

/-- Section 3.3 counterexample (`n = 4, m = 3`): $\varepsilon_4 \otimes \varepsilon_3$ is not an
extreme point of $UCPT(\mathbb{C}^4 \otimes \mathbb{C}^3)$. -/
theorem not_kronecker_ohnoChannel4_ohnoChannel3_mem_extremePoints :
    kroneckerCLM ohnoChannel4 ohnoChannel3 ∉
      (ucptEndSet (Fin 4 × Fin 3)).extremePoints ℝ :=
  (not_kronecker_mem_extremePoints_ucptEndSet_of_rpow_lt_choiRank
    (φ := ohnoChannel4CP) (ψ := ohnoChannel3CP) rfl rfl
    rpow_quarter_two_mul_four_lt_choiRank rpow_quarter_two_mul_three_lt_choiRank).2

/-- Section 3.3 counterexample (`n = 4, m = 4`): $\varepsilon_4 \otimes \varepsilon_4$ is not an
extreme point of $UCPT(\mathbb{C}^4 \otimes \mathbb{C}^4)$. -/
theorem not_kronecker_ohnoChannel4_ohnoChannel4_mem_extremePoints :
    kroneckerCLM ohnoChannel4 ohnoChannel4 ∉
      (ucptEndSet (Fin 4 × Fin 4)).extremePoints ℝ :=
  (not_kronecker_mem_extremePoints_ucptEndSet_of_rpow_lt_choiRank
    (φ := ohnoChannel4CP) (ψ := ohnoChannel4CP) rfl rfl
    rpow_quarter_two_mul_four_lt_choiRank rpow_quarter_two_mul_four_lt_choiRank).2

end Counterexamples

end Papers.arxiv_2305_05795
