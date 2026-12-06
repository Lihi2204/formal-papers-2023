module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "On the characters of a
   certain series of N=4 superconformal modules", arXiv:2301.04028,
   https://arxiv.org/abs/2301.04028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.AffineA11.AffineA11
public import PaperLib.Algebra.Lie.AffineA11.AffineA11Loop
public import PaperLib.Algebra.Vertex.SmallN4Module
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.AppellLerch
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# Formal Disproofs of Source Boundary and Typographical Discrepancies (`arXiv:2301.04028v1`)

Proves formal counterexamples strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) to the repairable typographical discrepancies in
`main.tex` (`arXiv:2301.04028v1`), together with explicit joint
non-vacuity witnesses (with the series-bound disproofs of Proposition 5.1 `2)(iv)` and
Proposition 8.2 `2)(i)` in `CounterexamplesProp51.lean` and `CounterexamplesProp82.lean`):

1. **Note 4.1 (`main.tex:1024–1049`)**: Cases `(II)` and `(IV)` for $\overline{y}^{-1}(z)$ and
   $\overline{y}^{-1}(z + \tau\beta)$ are transposed (`(II)` has
   $\overline{y} = r_\theta r_{\alpha_2}$, so $\overline{y}^{-1}(z_1, z_2) = (-z_1, -z_2)$,
   whereas `(IV)` has $\overline{y} = r_\theta$, so $\overline{y}^{-1}(z_1, z_2) = (z_2, z_1)$).
   Wakimoto already used the true formulas in Lemma 4.1 (`main.tex:1077–1100`).
2. **Proposition 5.1 `2)(i)` (`main.tex:1879–1887`), Lemma 7.1 `2)(i)` (`main.tex:2798`), and
   Proposition 8.2 `2)(i)` (`main.tex:3360–3372`)**: Omit the overall minus sign `-` in the
   untwisted Neveu--Schwarz supercharacter numerator $\overset{N=4}{R}{}^{(-)} \cdot
   \mathrm{ch}^{(-)}$
   (refuted at $M = 1, m = 1, m_2 = 0, k_1 = k_2 = 0, \heartsuit = \mathrm{I}$ on the trivial module
   $L^{\mathrm{NS}}(0, 0, 0; \bar{0})$ at $(\tau, z) = (i, -i/4) \in \mathcal{S}_{N=4}$). Wakimoto
   restored this `-` sign in Lemma 9.1 `2)(i)–(ii)` and Lemma 11.1 `2)(i)–(ii)`.
3. **Lemma 9.2 `2)(i)` (`main.tex:3570–3582`)**: Omits the leading minus sign `-` when dividing
   Eq. (9.2a) (`+i ...`) by $\overset{N=4}{R}{}^{(+)\mathrm{tw}}$ (`-i ...`), refuted at $M = 1,
   j = 0, (\tau, z) = (i, -i/4) \in \mathcal{S}_{N=4}$. Wakimoto used the true `-` sign when
   proving Theorem 9.2 (`main.tex:3886–3890`).
4. **Lemma 3.3 (`\label{lemma:2022-1120a}`, `main.tex:894–912`)**: Stated for
   $m, m_2 \in \mathbb{Z}_{\ge 0}$ with $0 \le m_2 \le m$, permitting the critical level
   $m = m_2 = 0$ ($\Lambda = 0$, $K(0) = 0$). Comparing the double pole of
   `a11Denom false τ z₁ z₂` and $\Phi^{(A(1|1))[0, 1]}(\tau, z_1, z_2, 0)$ as $z_1 = ir \to 0^+$
   forces $\eta(\tau)^2 = e^{\pi i \tau / 6}$ for all $\tau \in \mathbb{H}$, contradicting
   Dedekind's modular $S$-transformation at $\tau = 12i$.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04028

open Complex Filter Topology ModularForm PaperLib.Algebra.Lie.AffineA11
  PaperLib.Algebra.Vertex.SmallN4
open scoped Real ModularForm

private lemma notMem_lat_of_im_bounds {τ w : ℂ} (hτ : 0 < τ.im)
    (hlo : -τ.im < w.im) (hhi : w.im < τ.im) (hne0 : w.im ≠ 0) :
    w ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice := by
  intro hmem
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
    Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im, Complex.intCast_re,
    zero_mul] at hlo hhi hne0
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    nlinarith
  · exact hne0 (by simp)
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith

private lemma appellA11Phi_self_sub_tau_eq_zero (m : ℝ) (τ w t : ℂ) :
    appellA11Phi m (m + 1) τ w (w - τ) t = 0 := by
  rw [appellA11Phi_def, appellA11Phi1_def, appellA11Phi2_def, ← mul_sub]
  suffices hsum : (∑' j : ℤ, appellA11Term1 m (m + 1) τ w (w - τ) j) =
      ∑' j : ℤ, appellA11Term2 m (m + 1) τ w (w - τ) j by
    rw [hsum, sub_self, mul_zero]
  let e : ℤ ≃ ℤ := ⟨fun j ↦ -j - 1, fun j ↦ -j - 1, fun j ↦ by ring, fun j ↦ by ring⟩
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [e, Equiv.coe_fn_mk, appellA11Term1_def, appellA11Term2_def]
  set E : ℂ := cexp (2 * π * I * (w + (j : ℂ) * τ))
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hinv : cexp (2 * π * I * (-(w - τ) + ((-j - 1 : ℤ) : ℂ) * τ)) = E⁻¹ := by
    dsimp only [E]
    rw [← Complex.exp_neg]
    congr 1; push_cast; ring
  rw [hinv]
  have hden : (1 - E⁻¹) ^ 2 = (1 - E) ^ 2 / E ^ 2 := by field_simp [hE0]; ring
  rw [hden, div_div_eq_mul_div, ← Complex.exp_nat_mul]
  congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-! ### 1. Disproof of Verbatim Note 4.1 Cases `(II)` and `(IV)` (`main.tex:1024–1049`) -/

/-- Joint non-vacuity witness `(z₁, z₂) = (1, 0)` for Note 4.1 (`finiteCoord 1 0 ≠ 0`). -/
theorem erratum_note_4_1_witness :
    ∃ z₁ z₂ : ℂ, finiteCoord z₁ z₂ ≠ 0 := by
  refine ⟨1, 0, fun h ↦ ?_⟩
  have h2 := congrArg Cartan.alpha2 h; simp at h2

/-- **Disproof of verbatim Note 4.1 `(II)` (`main.tex:1028`, `arXiv:2301.04028v1`)**:
for $\Pi^{(M)(\mathrm{II})}_{k_1, k_2}$ ($\overline{y} = r_\theta r_{\alpha_2}$), the claim
$\overline{y}^{-1}(z_1, z_2) = (z_2, z_1)$ is false at $(z_1, z_2) = (1, 0)$. -/
theorem not_note_4_1_II_verbatim :
    ¬ (∀ z₁ z₂ : ℂ, AdmissibleType.II.weylElem.symm (finiteCoord z₁ z₂) = finiteCoord z₂ z₁) := by
  intro h
  have h10 := congrArg Cartan.alpha2 (h 1 0)
  rw [AdmissibleType.weylElem_symm_finiteCoord] at h10; simp at h10; norm_num at h10

/-- **Disproof of verbatim Note 4.1 `(IV)` (`main.tex:1046`, `arXiv:2301.04028v1`)**:
for $\Pi^{(M)(\mathrm{IV})}_{k_1, k_2}$ ($\overline{y} = r_\theta$), the claim
$\overline{y}^{-1}(z_1, z_2) = (-z_1, -z_2)$ is false at $(z_1, z_2) = (1, 0)$. -/
theorem not_note_4_1_IV_verbatim :
    ¬ (∀ z₁ z₂ : ℂ,
      AdmissibleType.IV.weylElem.symm (finiteCoord z₁ z₂) = finiteCoord (-z₁) (-z₂)) := by
  intro h
  have h10 := congrArg Cartan.alpha2 (h 1 0)
  rw [AdmissibleType.weylElem_symm_finiteCoord] at h10; simp at h10; norm_num at h10

/-! ### 2. Disproofs for Prop. 5.1 `2)(i)`, Lemma 7.1 `2)(i)`, and Prop. 8.2 `2)(i)` -/

/-- Joint non-vacuity witness for Proposition 5.1 2)(i), Lemma 7.1 2)(i), and Proposition 8.2 2)(i):
$(M, m, m_2, k_1, k_2) = (1, 1, 0, 0, 0)$ and $(\tau, z) = (i, -i/4) \in \mathcal{S}_{N=4}$. -/
theorem erratum_prop_5_1_2_witness :
    0 < (1 : ℕ) ∧ Nat.Coprime 1 1 ∧ AdmissibleType.I.paramRange 1 0 0 ∧
      2 * (0 : ℤ) + 0 = (1 : ℤ) - 1 ∧ InSmallN4Strip I (-I / 4) := by
  refine ⟨Nat.one_pos, Nat.coprime_one_left 1, ?_, by omega, ?_⟩
  · simp [AdmissibleType.paramRange_def]
  · rw [inSmallN4Strip_iff]; simp; norm_num

/-- Joint non-vacuity witness for Proposition 5.1 2)(i) (`main.tex:1879–1887`), showing also
$0 \le m_2 \le m$ and that $\Lambda^{(1)[K(1), 0](\mathrm{I})}_{0, 0}$ induces central charge,
conformal weight, and $J_0$-charge $(0, 0, 0)$. -/
theorem erratum_prop_5_1_2_i_witness :
    let lam := principalAdmissibleWeight .I 1 1 0 0 0
    0 < (1 : ℕ) ∧ Nat.Coprime 1 1 ∧ (0 : ℕ) ≤ 1 ∧
      AdmissibleType.I.paramRange 1 0 0 ∧ InSmallN4Strip I (-I / 4) ∧
      centralCharge lam = 0 ∧ conformalWeight lam = 0 ∧ jCharge lam = 0 := by
  dsimp only
  refine ⟨Nat.one_pos, Nat.coprime_one_left 1, Nat.zero_le 1,
    erratum_prop_5_1_2_witness.2.2.1, erratum_prop_5_1_2_witness.2.2.2.2, ?_, ?_, ?_⟩
  · rw [centralCharge_principalAdmissibleWeight .I one_ne_zero]; norm_num
  · rw [conformalWeight_principalAdmissibleWeight .I one_ne_zero one_ne_zero]; simp; norm_num
  · rw [jCharge_principalAdmissibleWeight .I one_ne_zero]; simp

/-- Exact evaluation $\Psi^{[1, 1; 0; 0]}_{1/2, -1/2}(\tau, z, z, 0) =
-\overset{N=4}{R}{}^{(-)}_{\mathrm{NS}}(\tau, z)$ on $\mathcal{S}_{N=4}$ under standard Lean axioms.
-/
theorem appellPsi_one_trivial_eq_neg_smallN4Denom {τ z : ℂ} (hz : InSmallN4Strip τ z) :
    appellPsi 1 1 0 0 (1 / 2) (-1 / 2) τ z z 0 = -smallN4Denom .NS false τ z := by
  have hτ : 0 < τ.im := hz.im_tau_pos
  have him := (inSmallN4Strip_iff τ z).mp hz
  have hz1 : z + ((1 / 2 : ℝ) : ℂ) * τ + (0 : ℝ) ∉
      (UpperHalfPlane.periodPair ⟨((1 : ℕ) : ℂ) * τ, im_natCast_mul_pos Nat.one_pos hτ⟩).lattice :=
    notMem_lat_of_im_bounds (by simpa using hτ)
      (by simp; linarith [him.1]) (by simp; linarith [him.2]) (by simp; linarith [him.1])
  have hz2 : z + ((-1 / 2 : ℝ) : ℂ) * τ - (0 : ℝ) ∉
      (UpperHalfPlane.periodPair ⟨((1 : ℕ) : ℂ) * τ, im_natCast_mul_pos Nat.one_pos hτ⟩).lattice :=
    notMem_lat_of_im_bounds (by simpa using hτ)
      (by simp; linarith [him.1]) (by simp; linarith [him.2]) (by simp; linarith [him.2])
  have hpsi := appellPsi_one_int_eq Nat.one_pos 0 0 (1 / 2) (-1 / 2) hτ z z 0 hz1 hz2
  simp only [Int.cast_zero, Nat.cast_one, one_mul, ofReal_zero, add_zero, sub_zero] at hpsi
  rw [hpsi, show z + z + (((1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ)) * τ = 2 * z by push_cast; ring,
    show z + ((1 / 2 : ℝ) : ℂ) * τ = z + τ / 2 by push_cast; ring,
    show z + ((-1 / 2 : ℝ) : ℂ) * τ = z - τ / 2 by push_cast; ring,
    jacobiTheta11_add_half_tau, jacobiTheta11_sub_half_tau]
  have hprod :
      (-I * cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta01 τ z) *
        (I * cexp (-π * I * τ / 4 + π * I * z) * jacobiTheta01 τ z) =
      cexp (-π * I * τ / 2) * jacobiTheta01 τ z ^ 2 := by
    rw [show (-I * cexp (-π * I * τ / 4 - π * I * z) * jacobiTheta01 τ z) *
          (I * cexp (-π * I * τ / 4 + π * I * z) * jacobiTheta01 τ z) =
        (-I * I) * (cexp (-π * I * τ / 4 - π * I * z) *
          cexp (-π * I * τ / 4 + π * I * z)) * jacobiTheta01 τ z ^ 2 by ring,
      show -I * I = (1 : ℂ) by rw [neg_mul, I_mul_I, neg_neg], one_mul, ← Complex.exp_add]
    congr 2; ring
  have hexp :
      cexp (2 * π * I * (((1 / 2 : ℝ) : ℂ) * ((-1 / 2 : ℝ) : ℂ) * τ +
        ((-1 / 2 : ℝ) : ℂ) * z + ((1 / 2 : ℝ) : ℂ) * z) / 1) = cexp (-π * I * τ / 2) := by
    congr 1; push_cast; ring
  rw [hprod, hexp, smallN4Denom_def]
  field_simp [Complex.exp_ne_zero (-π * I * τ / 2),
    (jacobiTheta_ne_zero_of_inSmallN4Strip hz).2.1]

/-- Exact evaluation of the Proposition 5.1 2)(i) right-hand side at
$(M, m, m_2, k_1, k_2) = (1, 1, 0, 0, 0)$ on $\mathcal{S}_{N=4}$ under standard Lean axioms. -/
theorem appellA11Phi_one_trivial_eq_neg_smallN4Denom {τ z : ℂ} (hz : InSmallN4Strip τ z) :
    cexp (-2 * π * I * (1 : ℕ) / (1 : ℕ) * (0 : ℤ) * z) *
        cexp (-2 * π * I * τ *
          (((1 : ℕ) : ℂ) / (1 : ℕ) * ((0 : ℤ) + 1 / 2) * ((0 : ℤ) + (0 : ℤ) + 1 / 2))) *
        appellA11Phi 1 ((0 : ℕ) + 1) ((1 : ℕ) * τ)
          (z + ((0 : ℤ) + 1 / 2) * τ) (z - ((0 : ℤ) + (0 : ℤ) + 1 / 2) * τ) 0 =
      -smallN4Denom .NS false τ z := by
  have hτ : 0 < τ.im := hz.im_tau_pos
  have him := (inSmallN4Strip_iff τ z).mp hz
  have hlat1 : z + τ / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    notMem_lat_of_im_bounds hτ
      (by simp; linarith [him.1]) (by simp; linarith [him.2]) (by simp; linarith [him.1])
  have hlat2 : z - τ / 2 ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice :=
    notMem_lat_of_im_bounds hτ
      (by simp; linarith [him.1]) (by simp; linarith [him.2]) (by simp; linarith [him.2])
  have hvan : appellA11Phi 1 (1 + 1) τ (z + τ / 2) (z - τ / 2) 0 = 0 := by
    rw [show z - τ / 2 = (z + τ / 2) - τ by ring]
    exact appellA11Phi_self_sub_tau_eq_zero 1 τ (z + τ / 2) 0
  have hdiff := appellA11Phi_sub_add_one one_pos 1 hτ (z + τ / 2) (z - τ / 2) 0
  rw [hvan, sub_zero] at hdiff
  have hint := appellPhi_one_int hτ 1 (z + τ / 2) (z - τ / 2) 0
    ((forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice hτ _).mpr hlat1)
    ((forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice hτ _).mpr hlat2)
  have hpsi : cexp (-π * I * τ / 2) * appellPhi 1 0 τ (z + τ / 2) (z - τ / 2) 0 =
      appellPsi 1 1 0 0 (1 / 2) (-1 / 2) τ z z 0 := by
    rw [appellPsi_def]; congr 1
    · congr 1; push_cast; ring
    · congr 1 <;> push_cast <;> ring
  have hpre : cexp (-2 * π * I * (1 : ℕ) / (1 : ℕ) * (0 : ℤ) * z) *
        cexp (-2 * π * I * τ *
          (((1 : ℕ) : ℂ) / (1 : ℕ) * ((0 : ℤ) + 1 / 2) * ((0 : ℤ) + (0 : ℤ) + 1 / 2))) =
      cexp (-π * I * τ / 2) := by
    simp only [Nat.cast_one, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      div_one, zero_add]; congr 1; ring
  rw [hpre, show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num, show ((1 : ℕ) : ℂ) * τ = τ by simp,
    show z + ((0 : ℤ) + 1 / 2) * τ = z + τ / 2 by push_cast; ring,
    show z - ((0 : ℤ) + (0 : ℤ) + 1 / 2) * τ = z - τ / 2 by push_cast; ring, hdiff,
    show appellPhi 1 1 τ (z + τ / 2) (z - τ / 2) 0 =
      appellPhi 1 0 τ (z + τ / 2) (z - τ / 2) 0 by simpa using hint,
    hpsi, appellPsi_one_trivial_eq_neg_smallN4Denom hz]

/-- **Disproof of verbatim Proposition 5.1 `2)(i)` (`main.tex:1879–1887`, `arXiv:2301.04028v1`)**:
at the valid admissible parameters $(M, m, m_2, k_1, k_2) = (1, 1, 0, 0, 0)$ (where
$H(\Lambda^{(1)[K(1), 0](\mathrm{I})}_{0, 0}) \cong L^{\mathrm{NS}}(0, 0, 0; \bar{0})$ has
supercharacter $1$) and $(\tau, z) = (i, -i/4) \in \mathcal{S}_{N=4}$, omitting the leading minus
sign falsifies the $\Phi^{(A(1|1))[m, m_2+1]}$ formula of Proposition 5.1 `2)(i)`. -/
theorem not_prop_5_1_2_i_verbatim :
    smallN4Denom .NS false I (-I / 4) *
        smallN4Char .NS false (smallN4IrredGrading ℂ .NS 0 0 0 0) I (-I / 4) ≠
      cexp (-2 * π * I * (1 : ℕ) / (1 : ℕ) * (0 : ℤ) * (-I / 4)) *
        cexp (-2 * π * I * I *
          (((1 : ℕ) : ℂ) / (1 : ℕ) * ((0 : ℤ) + 1 / 2) *
            ((0 : ℤ) + (0 : ℤ) + 1 / 2))) *
        appellA11Phi 1 ((0 : ℕ) + 1) ((1 : ℕ) * I)
          (-I / 4 + ((0 : ℤ) + 1 / 2) * I)
          (-I / 4 - ((0 : ℤ) + (0 : ℤ) + 1 / 2) * I) 0 := by
  have hstrip : InSmallN4Strip I (-I / 4) := erratum_prop_5_1_2_witness.2.2.2.2
  have hc0 : smallN4Char .NS false (smallN4IrredGrading ℂ .NS 0 0 0 0) I (-I / 4) = 1 := by
    rw [smallN4Char_irred_zero]; simp
  rw [hc0, mul_one, appellA11Phi_one_trivial_eq_neg_smallN4Denom hstrip]
  intro heq
  have hden_ne : smallN4Denom .NS false I (-I / 4) ≠ 0 :=
    smallN4Denom_ne_zero_of_inSmallN4Strip .NS false hstrip
  have h2 : (2 : ℂ) * smallN4Denom .NS false I (-I / 4) = 0 := by linear_combination heq
  exact mul_ne_zero two_ne_zero hden_ne h2

/-- **Disproof of verbatim Proposition 8.2 `2)(i)` / Lemma 7.1 `2)(i)` (`main.tex:2798, 3361`,
`arXiv:2301.04028v1`) at $m = 1$**: at $(M, m, m_2, k_1, k_2) = (1, 1, 0, 0, 0)$ (where
$H(\Lambda^{(1)[K(1), 0](\mathrm{I})}_{0, 0})$ is the trivial Neveu--Schwarz module
$L^{\mathrm{NS}}(0, 0, 0; \bar{0})$ with supercharacter $1$), omitting the leading minus sign
falsifies the supercharacter numerator identity on $\mathcal{S}_{N=4}$. -/
theorem not_prop_8_2_2_i_verbatim :
    smallN4Denom .NS false I (-I / 4) *
        smallN4Char .NS false (smallN4IrredGrading ℂ .NS 0 0 0 0) I (-I / 4) ≠
      appellPsi 1 1 0 0 (1 / 2) (-1 / 2) I (-I / 4) (-I / 4) 0 := by
  have hstrip : InSmallN4Strip I (-I / 4) := erratum_prop_5_1_2_witness.2.2.2.2
  have hc0 : smallN4Char .NS false (smallN4IrredGrading ℂ .NS 0 0 0 0) I (-I / 4) = 1 := by
    rw [smallN4Char_irred_zero]; simp
  rw [hc0, mul_one, appellPsi_one_trivial_eq_neg_smallN4Denom hstrip]
  intro heq
  have hden_ne : smallN4Denom .NS false I (-I / 4) ≠ 0 :=
    smallN4Denom_ne_zero_of_inSmallN4Strip .NS false hstrip
  have h2 : (2 : ℂ) * smallN4Denom .NS false I (-I / 4) = 0 := by linear_combination heq
  exact mul_ne_zero two_ne_zero hden_ne h2

/-! ### 3. Disproof of Verbatim Lemma 9.2 `2)(i)` (`main.tex:3570–3582`) -/

/-- Joint non-vacuity witness for Lemma 9.2 2)(i): $M = 1 > 0$, $j = 0 \in I^{[1], R}$, and
$(\tau, z) = (i, -i/4) \in \mathcal{S}_{N=4}$. -/
theorem erratum_lemma_9_2_2_i_witness :
    0 < (1 : ℕ) ∧ InSmallN4Strip I (-I / 4) :=
  ⟨Nat.one_pos, erratum_prop_5_1_2_witness.2.2.2.2⟩

/-- **Disproof of verbatim Lemma 9.2 2)(i) (`main.tex:3570–3582`, `arXiv:2301.04028v1`)**:
at $M = 1$, $j = 0$, and $(\tau, z) = (i, -i/4) \in \mathcal{S}_{N=4}$, the left-hand side
$\Psi^{[1, 1; 0; 1/2]}_{0, 0; 0}(\tau, z, z, 0) / \overset{N=4}{R}{}^{(+)\mathrm{tw}}(\tau, z)$
equals $-1$, whereas the printed right-hand side without the leading `-` sign equals $+1$. -/
theorem not_lemma_9_2_2_i_verbatim :
    let τ : ℂ := I
    let z : ℂ := -I / 4
    appellPsi 1 1 0 (1 / 2) 0 0 τ z z 0 / smallN4Denom .R true τ z ≠
      cexp (2 * π * I * (0 : ℝ) ^ 2 * τ / (1 : ℕ)) *
        cexp (4 * π * I * (0 : ℝ) * z / (1 : ℕ)) *
        ((jacobiTheta00 ((1 : ℕ) * τ) (z + (0 : ℝ) * τ) *
          jacobiTheta01 ((1 : ℕ) * τ) (z + (0 : ℝ) * τ) *
          jacobiTheta11 ((1 : ℕ) * τ) (z + (0 : ℝ) * τ)) /
          jacobiTheta10 ((1 : ℕ) * τ) (z + (0 : ℝ) * τ)) *
        (jacobiTheta10 τ z /
          (jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta11 τ z)) := by
  dsimp only; set τ : ℂ := I; set z : ℂ := -I / 4
  have hstrip : InSmallN4Strip τ z := erratum_prop_5_1_2_witness.2.2.2.2
  have hτ : 0 < τ.im := hstrip.im_tau_pos; have him := (inSmallN4Strip_iff τ z).mp hstrip
  obtain ⟨h00, h01, h10, h11⟩ := jacobiTheta_ne_zero_of_inSmallN4Strip hstrip
  have hz1 : z + ((0 : ℝ) : ℂ) * τ + ((1 / 2 : ℝ) : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨((1 : ℕ) : ℂ) * τ, im_natCast_mul_pos Nat.one_pos hτ⟩).lattice :=
    notMem_lat_of_im_bounds (by simpa using hτ)
      (by simp; linarith [him.1]) (by simp; linarith [him.2]) (by simp; linarith [him.2])
  have hz2 : z + ((0 : ℝ) : ℂ) * τ - ((1 / 2 : ℝ) : ℂ) ∉
      (UpperHalfPlane.periodPair ⟨((1 : ℕ) : ℂ) * τ, im_natCast_mul_pos Nat.one_pos hτ⟩).lattice :=
    notMem_lat_of_im_bounds (by simpa using hτ)
      (by simp; linarith [him.1]) (by simp; linarith [him.2]) (by simp; linarith [him.2])
  have hpsi := appellPsi_one_int_eq Nat.one_pos 0 (1 / 2) 0 0 hτ z z 0 hz1 hz2
  simp only [Int.cast_zero, Nat.cast_one, one_mul, ofReal_zero, zero_mul, add_zero, sub_zero,
    div_one, mul_zero, Complex.exp_zero] at hpsi
  have hlhs : appellPsi 1 1 0 (1 / 2) 0 0 τ z z 0 / smallN4Denom .R true τ z = -1 := by
    rw [hpsi, show z + z = 2 * z by ring, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; ring,
      jacobiTheta11_add_half, jacobiTheta11_sub_half, eta_cube_mul_jacobiTheta11_two_mul hτ z,
      (smallN4Denom_eq_theta_quot hτ z).2.2.1 h10]
    field_simp [h00, h01, h10, h11]
  have hrhs :
      cexp (2 * π * I * (0 : ℝ) ^ 2 * τ / (1 : ℕ)) *
        cexp (4 * π * I * (0 : ℝ) * z / (1 : ℕ)) *
        ((jacobiTheta00 ((1 : ℕ) * τ) (z + (0 : ℝ) * τ) *
          jacobiTheta01 ((1 : ℕ) * τ) (z + (0 : ℝ) * τ) *
          jacobiTheta11 ((1 : ℕ) * τ) (z + (0 : ℝ) * τ)) /
          jacobiTheta10 ((1 : ℕ) * τ) (z + (0 : ℝ) * τ)) *
        (jacobiTheta10 τ z /
          (jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta11 τ z)) = 1 := by
    simp only [Nat.cast_one, one_mul, ofReal_zero, zero_mul, add_zero, sq, mul_zero, zero_div,
      Complex.exp_zero]
    field_simp [h00, h01, h10, h11]
  rw [hlhs, hrhs]; norm_num

/-! ### 4. Disproof of Verbatim Lemma 3.3 at Critical Level $m = m_2 = 0$ (`main.tex:896`) -/

/-- Joint non-vacuity witness for Lemma 3.3 at $m = m_2 = 0$: $0 \le 0$ and
$(12i, i/2, -6i) \in \mathcal{C}_{\mathrm{WK}}$. -/
theorem erratum_lemma_3_3_witness :
    (0 : ℕ) ≤ 0 ∧ InWeylKacCone (12 * I) (I / 2) (-6 * I) := by
  refine ⟨le_rfl, (inWeylKacCone_iff _ _ _).mpr ?_⟩
  simp; norm_num

private lemma tendsto_ofReal_mul_I_nhdsNE :
    Tendsto (fun r : ℝ ↦ (r : ℂ) * I) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa using ((Complex.continuous_ofReal.tendsto (0 : ℝ)).mul_const I).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) Complex.I_ne_zero

private lemma tendsto_mul_a11Denom_false_zero {τ : ℂ} (hτ : 0 < τ.im) :
    let z₂ : ℂ := -((τ.im / 2 : ℝ) : ℂ) * I
    Tendsto (fun r : ℝ ↦ ((r : ℂ) * I) ^ 2 * a11Denom false τ ((r : ℂ) * I) z₂)
      (𝓝[>] 0) (𝓝 (-cexp (π * I * τ / 6) / (4 * π ^ 2 * η τ ^ 2))) := by
  intro z₂
  have hz2_im : z₂.im = -(τ.im / 2) := by simp [z₂]
  have hz2_ne : jacobiTheta11 τ z₂ ≠ 0 :=
    jacobiTheta11_ne_zero hτ (notMem_lat_of_im_bounds hτ (by linarith) (by linarith) (by linarith))
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have heta_ne : η τ ≠ 0 := eta_ne_zero hτ
  have hderiv_ne : (-2 * (π : ℂ) * η τ ^ 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) (pow_ne_zero 3 heta_ne)
  have hcont_w : Continuous fun r : ℝ ↦ (r : ℂ) * I :=
    Complex.continuous_ofReal.mul continuous_const
  have hslope : Tendsto (fun w : ℂ ↦ jacobiTheta11 τ w / w) (𝓝[≠] 0) (𝓝 (-2 * π * η τ ^ 3)) := by
    refine (hasDerivAt_jacobiTheta11_zero hτ).tendsto_slope_zero.congr fun w ↦ ?_
    simp [jacobiTheta11_zero, div_eq_inv_mul]
  have hinv : Tendsto (fun r : ℝ ↦ ((r : ℂ) * I) / jacobiTheta11 τ ((r : ℂ) * I))
      (𝓝[>] 0) (𝓝 ((-2 * π * η τ ^ 3)⁻¹)) :=
    ((hslope.inv₀ hderiv_ne).comp tendsto_ofReal_mul_I_nhdsNE).congr fun r ↦ by simp [inv_div]
  have hth_add : Tendsto (fun r : ℝ ↦ jacobiTheta11 τ ((r : ℂ) * I + z₂))
      (𝓝[>] 0) (𝓝 (jacobiTheta11 τ z₂)) :=
    (((differentiable_jacobiTheta11 hτ).continuous.tendsto z₂).comp
      (by simpa using (hcont_w.tendsto (0 : ℝ)).add_const z₂)).mono_left nhdsWithin_le_nhds
  have hth_sub : Tendsto (fun r : ℝ ↦ jacobiTheta11 τ ((r : ℂ) * I - z₂))
      (𝓝[>] 0) (𝓝 (-jacobiTheta11 τ z₂)) := by
    have ht : Tendsto (fun r : ℝ ↦ jacobiTheta11 τ ((r : ℂ) * I - z₂)) (𝓝 0)
        (𝓝 (jacobiTheta11 τ (-z₂))) :=
      ((differentiable_jacobiTheta11 hτ).continuous.tendsto (-z₂)).comp
        (by simpa using (hcont_w.tendsto (0 : ℝ)).sub_const z₂)
    simpa [jacobiTheta11_neg] using ht.mono_left nhdsWithin_le_nhds
  have hprod := (((tendsto_const_nhds (x := cexp (π * I * τ / 6) * η τ ^ 4)).mul
    ((hth_add.mul hth_sub).div_const (jacobiTheta11 τ z₂ ^ 2))).mul (hinv.pow 2))
  have hlim_eq : cexp (π * I * τ / 6) * η τ ^ 4 *
        (jacobiTheta11 τ z₂ * -jacobiTheta11 τ z₂ / jacobiTheta11 τ z₂ ^ 2) *
        ((-2 * π * η τ ^ 3)⁻¹) ^ 2 =
      -cexp (π * I * τ / 6) / (4 * π ^ 2 * η τ ^ 2) := by
    field_simp [hpi_ne, heta_ne, hz2_ne]; ring
  rw [hlim_eq] at hprod
  refine hprod.congr fun r ↦ ?_
  rw [a11Denom_def]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

private lemma tendsto_mul_appellA11Phi_zero {τ : ℂ} (hτ : 0 < τ.im) (z₂ : ℂ) :
    Tendsto (fun r : ℝ ↦ ((r : ℂ) * I) ^ 2 * appellA11Phi 0 1 τ ((r : ℂ) * I) z₂ 0)
      (𝓝[>] 0) (𝓝 (-1 / (4 * π ^ 2))) := by
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set q₀ : ℝ := Real.exp (-π * τ.im)
  have hq0_pos : 0 < q₀ := Real.exp_pos _
  have hq0_lt1 : q₀ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have h1q_pos : 0 < 1 - q₀ := sub_pos.mpr hq0_lt1
  let g : ℤ → ℝ := fun j ↦ if j = 0 then 0 else q₀ ^ j.natAbs / (1 - q₀) ^ 2
  have hg_summ : Summable g := by
    have hgeom : Summable fun n : ℕ ↦ q₀ ^ n / (1 - q₀) ^ 2 :=
      (summable_geometric_of_lt_one hq0_pos.le hq0_lt1).div_const _
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩ <;>
      refine hgeom.congr_atTop ?_ <;>
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn <;>
      simp [g, show n ≠ 0 by omega]
  have hterm_le : ∀ {r : ℝ}, 0 < r → r < τ.im / 4 → ∀ j : ℤ, j ≠ 0 →
      ‖appellA11Term1 0 1 τ ((r : ℂ) * I) z₂ j‖ ≤ g j := by
    intro r hr0 hr4 j hj
    have hsimp : appellA11Term1 0 1 τ ((r : ℂ) * I) z₂ j =
        cexp (2 * π * I * ((r : ℂ) * I + (j : ℂ) * τ)) /
          (1 - cexp (2 * π * I * ((r : ℂ) * I + (j : ℂ) * τ))) ^ 2 := by
      rw [appellA11Term1_def]
      simp only [Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, zero_add]
      congr 1; congr 1; ring
    rw [hsimp]
    set E : ℂ := cexp (2 * π * I * ((r : ℂ) * I + (j : ℂ) * τ))
    have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
    have hE_norm : ‖E‖ = Real.exp (-2 * π * (r + (j : ℝ) * τ.im)) := by
      rw [Complex.norm_exp]; congr 1
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
        Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    simp only [g, hj, ↓reduceIte]
    have hq_exp : q₀ ^ j.natAbs = Real.exp ((j.natAbs : ℝ) * (-π * τ.im)) := by
      rw [← Real.exp_nat_mul]
    have hpow_q : q₀ ^ j.natAbs ≤ q₀ :=
      pow_le_of_le_one hq0_pos.le hq0_lt1.le (Int.natAbs_pos.mpr hj).ne'
    rcases lt_or_gt_of_ne hj with hj_neg | hj_pos
    · have hj_eq : (j : ℝ) = -(j.natAbs : ℝ) := by exact_mod_cast (by omega : j = -(j.natAbs : ℤ))
      rw [show E / (1 - E) ^ 2 = E⁻¹ / (E⁻¹ - 1) ^ 2 by field_simp [hE_ne],
        norm_div, norm_pow, norm_inv, hE_norm, ← Real.exp_neg]
      have hexp_le : Real.exp (-(-2 * π * (r + (j : ℝ) * τ.im))) ≤ q₀ ^ j.natAbs := by
        rw [hq_exp]; apply Real.exp_le_exp.mpr; rw [hj_eq]
        have hja : (1 : ℝ) ≤ j.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hj
        have h1 : 2 * r < (j.natAbs : ℝ) * τ.im := by nlinarith
        nlinarith [Real.pi_pos]
      have hden_ge : 1 - q₀ ≤ ‖E⁻¹ - 1‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) E⁻¹
        rw [norm_one, norm_inv, hE_norm, ← Real.exp_neg, norm_sub_rev] at htri; linarith
      exact div_le_div₀ (by positivity) hexp_le (sq_pos_of_pos h1q_pos)
        (pow_le_pow_left₀ h1q_pos.le hden_ge 2)
    · have hj_eq : (j : ℝ) = (j.natAbs : ℝ) := by
        have hjz : (j.natAbs : ℤ) = j := by omega
        rw [← Int.cast_natCast (R := ℝ) j.natAbs, hjz]
      rw [norm_div, norm_pow, hE_norm]
      have hexp_le : Real.exp (-2 * π * (r + (j : ℝ) * τ.im)) ≤ q₀ ^ j.natAbs := by
        rw [hq_exp]; apply Real.exp_le_exp.mpr; rw [hj_eq]
        have h1 : (j.natAbs : ℝ) * τ.im ≤ 2 * (r + (j.natAbs : ℝ) * τ.im) := by nlinarith
        nlinarith [Real.pi_pos]
      have hden_ge : 1 - q₀ ≤ ‖1 - E‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) E
        rw [norm_one, hE_norm] at htri; linarith
      exact div_le_div₀ (by positivity) hexp_le (sq_pos_of_pos h1q_pos)
        (pow_le_pow_left₀ h1q_pos.le hden_ge 2)
  have hle_tail : ∀ {r : ℝ}, 0 < r → r < τ.im / 4 → ∀ j : ℤ,
      ‖if j = 0 then (0 : ℂ) else appellA11Term1 0 1 τ ((r : ℂ) * I) z₂ j‖ ≤ g j := by
    intro r hr0 hr4 j
    by_cases hj : j = 0
    · simp [g, hj]
    · simp only [hj, ↓reduceIte]
      exact hterm_le hr0 hr4 j hj
  have hterm0 : Tendsto (fun r : ℝ ↦ ((r : ℂ) * I) ^ 2 * appellA11Term1 0 1 τ ((r : ℂ) * I) z₂ 0)
      (𝓝[>] 0) (𝓝 (-1 / (4 * π ^ 2))) := by
    have hder : HasDerivAt (fun w : ℂ ↦ 1 - cexp (2 * π * I * w)) (-(2 * π * I)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * I)).cexp).const_sub (1 : ℂ)
    have hslope : Tendsto (fun w : ℂ ↦ (1 - cexp (2 * π * I * w)) / w)
        (𝓝[≠] 0) (𝓝 (-(2 * π * I))) :=
      hder.tendsto_slope_zero.congr fun w ↦ by simp [div_eq_inv_mul]
    have hd_ne : -(2 * (π : ℂ) * I) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) Complex.I_ne_zero)
    have hinv : Tendsto (fun r : ℝ ↦ ((r : ℂ) * I) / (1 - cexp (2 * π * I * ((r : ℂ) * I))))
        (𝓝[>] 0) (𝓝 ((-(2 * π * I))⁻¹)) :=
      ((hslope.inv₀ hd_ne).comp tendsto_ofReal_mul_I_nhdsNE).congr fun r ↦ by simp [inv_div]
    have hexp0 : Tendsto (fun r : ℝ ↦ cexp (2 * π * I * ((r : ℂ) * I))) (𝓝[>] 0) (𝓝 1) := by
      have ht : Tendsto (fun r : ℝ ↦ 2 * π * I * ((r : ℂ) * I)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (((Complex.continuous_ofReal.tendsto (0 : ℝ)).mul_const I).const_mul
          (2 * π * I)).mono_left nhdsWithin_le_nhds
      have hce : Tendsto cexp (𝓝 0) (𝓝 1) := by simpa using Complex.continuous_exp.tendsto 0
      exact hce.comp ht
    have hmul := hexp0.mul (hinv.pow 2)
    rw [show (1 : ℂ) * ((-(2 * π * I))⁻¹) ^ 2 = -1 / (4 * π ^ 2) by
      field_simp [hpi_ne]; norm_num [Complex.I_sq]] at hmul
    refine hmul.congr fun r ↦ ?_
    rw [appellA11Term1_def, div_pow]
    simp only [Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, Int.cast_zero,
      mul_zero, zero_add, add_zero]; ring
  have htail : Tendsto (fun r : ℝ ↦ ((r : ℂ) * I) ^ 2 *
      ∑' j : ℤ, if j = 0 then 0 else appellA11Term1 0 1 τ ((r : ℂ) * I) z₂ j)
      (𝓝[>] 0) (𝓝 0) := by
    have hbound : Tendsto (fun r : ℝ ↦ r ^ 2 * ∑' j : ℤ, g j) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_pow 2).tendsto (0 : ℝ)).mul_const
        (∑' j : ℤ, g j)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < τ.im / 4 by linarith)] with r ⟨hr0, hr4⟩
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_I, mul_one]
    have hsm := hg_summ.of_norm_bounded (hle_tail hr0 hr4)
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsm.norm).trans
      (Summable.tsum_le_tsum (hle_tail hr0 hr4) hsm.norm hg_summ)) (sq_nonneg r)
  set C₂ : ℂ := ∑' j : ℤ, appellA11Term2 0 1 τ 0 z₂ j
  have hconst : Tendsto (fun r : ℝ ↦ ((r : ℂ) * I) ^ 2 * C₂) (𝓝[>] 0) (𝓝 0) := by
    have ht := (((Complex.continuous_ofReal.tendsto (0 : ℝ)).mul_const I).pow 2).mul_const C₂
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hcomb := (hterm0.add htail).sub hconst
  simp only [add_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < τ.im / 4 by linarith)] with r ⟨hr0, hr4⟩
  have hsumm_full : Summable fun j : ℤ ↦ appellA11Term1 0 1 τ ((r : ℂ) * I) z₂ j := by
    have hsingle : Summable fun j : ℤ ↦
        if j = 0 then appellA11Term1 0 1 τ ((r : ℂ) * I) z₂ 0 else 0 :=
      summable_of_ne_finset_zero (s := {0}) (fun j hj ↦ by simp [show j ≠ 0 by simpa using hj])
    refine (hsingle.add (hg_summ.of_norm_bounded (hle_tail hr0 hr4))).congr fun j ↦ ?_
    by_cases hj : j = 0 <;> simp [hj]
  have hsplit : ∑' j : ℤ, appellA11Term1 0 1 τ ((r : ℂ) * I) z₂ j =
      appellA11Term1 0 1 τ ((r : ℂ) * I) z₂ 0 +
      ∑' j : ℤ, if j = 0 then 0 else appellA11Term1 0 1 τ ((r : ℂ) * I) z₂ j := by
    simpa [eq_comm] using hsumm_full.tsum_eq_add_tsum_ite (0 : ℤ)
  have hphi2 : ∑' j : ℤ, appellA11Term2 0 1 τ ((r : ℂ) * I) z₂ j = C₂ :=
    tsum_congr fun j ↦ by simp [appellA11Term2_def]
  rw [appellA11Phi_def, appellA11Phi1_def, appellA11Phi2_def, hsplit, hphi2]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]; ring

/-- **Disproof of verbatim Lemma 3.3 (`\label{lemma:2022-1120a}`, `main.tex:896`,
`arXiv:2301.04028v1`)**: allowing the critical level $m = m_2 = 0$ in `Lemma 3.3` forces
$\widehat{R}^{(-)}(\tau, z_1, z_2) = \Phi^{(A(1|1))[0, 1]}(\tau, z_1, z_2, 0)$ throughout
$\mathcal{C}_{\mathrm{WK}}$ (since $L(0; 0)$ is $1$-dimensional with character $1$). Extracting the
double-pole coefficient as $z_1 = ir \to 0^+$ yields $\eta(\tau)^2 = e^{\pi i \tau / 6}$ for all
$\tau \in \mathbb{H}$, contradicting Dedekind's modular $S$-transformation at $\tau = 12i$. -/
theorem not_lemma_3_3_verbatim :
    ¬ (∀ (m m₂ : ℕ), m₂ ≤ m → ∀ {τ z₁ z₂ : ℂ}, InWeylKacCone τ z₁ z₂ → ∀ (t : ℂ),
      a11Denom false τ z₁ z₂ *
        a11Char false (a11IrredGrading (integrableWeight m m₂) 0) (coord τ z₁ z₂ t) =
      appellA11Phi m (m₂ + 1 : ℝ) τ z₁ z₂ t) := by
  intro h
  have h0 : ∀ {τ z₁ z₂ : ℂ}, InWeylKacCone τ z₁ z₂ →
      a11Denom false τ z₁ z₂ = appellA11Phi 0 1 τ z₁ z₂ 0 := by
    intro τ z₁ z₂ hcone
    have hm := h 0 0 le_rfl hcone 0
    have hw0 : integrableWeight ((0 : ℕ) : ℂ) ((0 : ℕ) : ℂ) = 0 := by ext <;> simp
    rw [hw0, a11Char_irred_zero] at hm; simpa using hm
  have heta_sq : ∀ {τ : ℂ}, 0 < τ.im → η τ ^ 2 = cexp (π * I * τ / 6) := by
    intro τ hτ
    set z₂ : ℂ := -((τ.im / 2 : ℝ) : ℂ) * I
    have hev : (fun r : ℝ ↦ ((r : ℂ) * I) ^ 2 * a11Denom false τ ((r : ℂ) * I) z₂) =ᶠ[𝓝[>] 0]
        fun r : ℝ ↦ ((r : ℂ) * I) ^ 2 * appellA11Phi 0 1 τ ((r : ℂ) * I) z₂ 0 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < τ.im / 4 by linarith)] with r ⟨hr0, hr4⟩
      have hcone : InWeylKacCone τ ((r : ℂ) * I) z₂ := by
        rw [inWeylKacCone_iff]
        simp only [z₂, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, Complex.neg_re, Complex.neg_im, mul_one, mul_zero, add_zero, neg_zero]
        exact ⟨hr0, by linarith, by linarith⟩
      rw [h0 hcone]
    have heq := tendsto_nhds_unique (tendsto_mul_a11Denom_false_zero hτ)
      ((tendsto_mul_appellA11Phi_zero hτ z₂).congr' hev.symm)
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have heta_ne : η τ ≠ 0 := eta_ne_zero hτ
    field_simp [hpi_ne, heta_ne] at heq; linear_combination heq
  have h12 : (0 : ℝ) < (12 * I : ℂ).im := by simp
  have h12_inv : (0 : ℝ) < (-1 / (12 * I) : ℂ).im := by
    rw [show (-1 / (12 * I) : ℂ) = (1 / 12 : ℂ) * I by
      field_simp [Complex.I_ne_zero]; norm_num [Complex.I_sq]]; simp
  have hsq_sqrt : ∀ {z : ℂ}, z ≠ 0 → Complex.sqrt z ^ 2 = z := by
    intro z hz
    rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (Complex.log z / 2) = Complex.log z by push_cast; ring,
      Complex.exp_log hz]
  have h12_ne : (12 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hS := ModularForm.eta_comp_eq_csqrt_I_inv h12
  change η (-1 / (12 * I)) = (Complex.sqrt I)⁻¹ * (Complex.sqrt (12 * I) * η (12 * I)) at hS
  have hS_sq : η (-1 / (12 * I)) ^ 2 = 12 * η (12 * I) ^ 2 := by
    rw [hS]
    calc ((Complex.sqrt I)⁻¹ * (Complex.sqrt (12 * I) * η (12 * I))) ^ 2
        = ((Complex.sqrt I) ^ 2)⁻¹ * (Complex.sqrt (12 * I)) ^ 2 * η (12 * I) ^ 2 := by ring
      _ = I⁻¹ * (12 * I) * η (12 * I) ^ 2 := by
          rw [hsq_sqrt Complex.I_ne_zero, hsq_sqrt h12_ne]
      _ = 12 * η (12 * I) ^ 2 := by field_simp [Complex.I_ne_zero]
  rw [heta_sq h12_inv, heta_sq h12] at hS_sq
  have harg1 : π * I * (-1 / (12 * I)) / 6 = ((-π / 72 : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.I_ne_zero]; ring
  have harg2 : π * I * (12 * I) / 6 = ((-2 * π : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [harg1, harg2, ← Complex.ofReal_exp, ← Complex.ofReal_exp] at hS_sq
  have hreal : Real.exp (-π / 72) = 12 * Real.exp (-2 * π) := by exact_mod_cast hS_sq
  have hexp_eq : Real.exp (143 * π / 72) = 12 := by
    have hmul : Real.exp (-π / 72) * Real.exp (2 * π) = 12 := by
      rw [hreal, mul_assoc, ← Real.exp_add]; norm_num
    rw [← Real.exp_add] at hmul; convert hmul using 2; ring
  have h3 : (3 : ℝ) ≤ 143 * π / 72 := by linarith [Real.two_le_pi]
  have hge : (16 : ℝ) < Real.exp 3 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 5
    simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hlt : Real.exp 3 ≤ Real.exp (143 * π / 72) := Real.exp_le_exp.mpr h3
  linarith

end Papers.arxiv_2301_04028
