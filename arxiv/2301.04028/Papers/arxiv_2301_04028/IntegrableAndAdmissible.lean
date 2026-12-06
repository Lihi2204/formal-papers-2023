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

public import PaperLib.Algebra.Lie.AffineA11.AffineA11Characters
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.ZwegersAppell

/-!
# Sections 2--4: Appell--Lerch Functions, Integrable Characters, and Principal Admissible Modules

Formalizes 100% of Sections 2, 3, and 4 of Minoru Wakimoto, *On the characters of a certain series
of N=4 superconformal modules* (`arXiv:2301.04028v1`, `main.tex:309–1625`):

- **Section 2 (`main.tex:309–557`)**:
  - Equations (2.2) & (2.3) (`eq_2_2_appellPhi_one_int`, `eq_2_3_appellPsi_one_int`).
  - **Lemma 2.1** (`lemma_2_1_1_S_transform`, `lemma_2_1_2_T_transform`).
  - **Lemma 2.2** (`lemma_2_2_1_lattice_shift`, `lemma_2_2_2_neg_swap`, `lemma_2_2_3_swap`,
    `lemma_2_2_4_neg_pair`).
  - **Note 2.1** (`note_2_1_appellA11Phi_sub_succ`).
- **Section 3 (`main.tex:560–913`)**:
  - Level $K(m) = -m$, integrable weights $\Lambda^{[K(m), m_2]}$, atypicality at $\alpha_1,
    \alpha_3$.
  - **Lemma 3.1** (`lemma_3_1_integrable_iff`), bilateral Kac-translation sum
    $F^{(\pm)}_{\Lambda + \rho}$ (`integrableSumF`).
  - **Note 3.1** (`note_3_1_i`, `note_3_1_ii`), **Note 3.2** (`note_3_2`), **Lemma 3.2**
    (`lemma_3_2_1`, `lemma_3_2_2`), and **Lemma 3.3 (repaired)**
    (`lemma_3_3_integrable_character_repaired`, sharp `0 < m` boundary repair with
    `a11Denom`).
- **Section 4 (`main.tex:916–1625`)**:
  - Principal admissible simple subsets $\Pi^{(M)(\heartsuit)}_{k_1, k_2}$
    (`admissibleSimpleRoots_eq_image`), **Note 4.1 (repaired)** (`note_4_1_repaired`),
    **Lemma 4.1** (`lemma_4_1_admissibleCoord`), **Note 4.2** (`note_4_2`), **Note 4.3**
    (`note_4_3`), **Lemma 4.2** (`lemma_4_2_admissible_char_eq_integrable`), **Proposition 4.1**
    (`prop_4_1_admissible_char`), **Proposition 4.2** (`prop_4_2_admissible_char_tw`), and
    `admissibleParamRange_witnesses`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04028

open Complex ModularForm PaperLib.ModularForm PaperLib.Algebra.Lie.AffineA11
open scoped Real ModularForm

/-! ### Section 2: Preliminaries (`main.tex:309–557`) -/

/-- **Equation (2.2) (`main.tex:362–370`)**: for $s \in \mathbb{Z}$ and $\mathrm{Im}(\tau) > 0$,
$\widetilde{\Phi}^{[1, s]}(\tau, z_1, z_2, t) = \Phi^{[1, s]}(\tau, z_1, z_2, t) =
\Phi^{[1, 0]}(\tau, z_1, z_2, t) =
-i e^{-2\pi i t} \frac{\eta(\tau)^3 \vartheta_{11}(\tau, z_1 + z_2)}
{\vartheta_{11}(\tau, z_1)\vartheta_{11}(\tau, z_2)}$ away from $\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem eq_2_2_appellPhi_one_int {τ : ℂ} (hτ : 0 < τ.im) (s : ℤ) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice)
    (hz₂ : z₂ ∉ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice) :
    appellPhiTilde 2 (s : ℝ) ⟨τ, hτ⟩ z₁ z₂ t = appellPhi 1 (s : ℝ) τ z₁ z₂ t ∧
      appellPhi 1 (s : ℝ) τ z₁ z₂ t = appellPhi 1 0 τ z₁ z₂ t ∧
      appellPhi 1 (s : ℝ) τ z₁ z₂ t =
        -I * cexp (-2 * π * I * t) *
          (η τ ^ 3 * jacobiTheta11 τ (z₁ + z₂) / (jacobiTheta11 τ z₁ * jacobiTheta11 τ z₂)) :=
  ⟨appellPhiTilde_two_int s ⟨τ, hτ⟩ z₁ z₂ t,
   appellPhi_one_int hτ s z₁ z₂ t
      ((forall_exp_two_pi_I_add_mul_ne_one_iff_notMem_lattice hτ _).mpr hz₁)
      ((forall_exp_two_pi_I_neg_add_mul_ne_one_iff_notMem_lattice hτ _).mpr hz₂),
   appellPhi_one_int_eq_eta_cube_mul_jacobiTheta11 hτ s z₁ z₂ t hz₁ hz₂⟩

/-- **Equation (2.3) (`main.tex:374–391`)**: Zwegers' completion identity, $s$-independence, and
theta-quotient formula for $\widetilde{\Psi}^{[M, 1; s; \varepsilon]}_{j, k}(\tau, z_1, z_2, t)$ and
$\Psi^{[M, 1; s; \varepsilon]}_{j, k}(\tau, z_1, z_2, t)$ when $s \in \mathbb{Z}$. -/
theorem eq_2_3_appellPsi_one_int {M : ℕ} (hM : 0 < M) (s : ℤ) (ε j k : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsiTilde M 2 hM (s : ℝ) ε j k ⟨τ, hτ⟩ z₁ z₂ t =
        appellPsi M 1 (s : ℝ) ε j k τ z₁ z₂ t ∧
      appellPsi M 1 (s : ℝ) ε j k τ z₁ z₂ t = appellPsi M 1 0 ε j k τ z₁ z₂ t ∧
      appellPsi M 1 (s : ℝ) ε j k τ z₁ z₂ t =
        -I * cexp (2 * π * I * (j * k * τ + k * z₁ + j * z₂ - t) / M) *
          (η (M * τ) ^ 3 * jacobiTheta11 (M * τ) (z₁ + z₂ + (j + k) * τ) /
            (jacobiTheta11 (M * τ) (z₁ + j * τ + ε) *
              jacobiTheta11 (M * τ) (z₂ + k * τ - ε))) :=
  ⟨appellPsiTilde_two_int hM s ε j k ⟨τ, hτ⟩ z₁ z₂ t,
   appellPsi_one_int_eq_zero hM s ε j k hτ z₁ z₂ t hz₁ hz₂,
   appellPsi_one_int_eq hM s ε j k hτ z₁ z₂ t hz₁ hz₂⟩

/-- **Lemma 2.1 1) (`\label{n4:lemma:2022-1207a}`, `main.tex:408–416`)**: modular
$S$-transformation of $\Psi^{[M, 1; 0; \varepsilon]}_{j, k; \varepsilon'}$. -/
theorem lemma_2_1_1_S_transform {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ)
    (hε : ε = 0 ∨ ε = 1 / 2) (hε' : ε' = 0 ∨ ε' = 1 / 2)
    (hj : ∃ n₁ : ℤ, j - ε' = n₁) (hk : ∃ n₂ : ℤ, k - ε' = n₂)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : ∀ a ∈ Finset.Ico (0 : ℤ) M,
      z₁ + ((ε : ℂ) + a) * τ + ε' ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : ∀ a ∈ Finset.Ico (0 : ℤ) M,
      z₂ + ((ε : ℂ) + a) * τ - ε' ∉
        (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 0 ε j k (-1 / τ) (z₁ / τ) (z₂ / τ) t =
      (τ / M) * cexp (2 * π * I * z₁ * z₂ / (M * τ)) *
        ∑ a ∈ Finset.Ico (0 : ℤ) M, ∑ b ∈ Finset.Ico (0 : ℤ) M,
          cexp (-2 * π * I * (((ε : ℂ) + a) * k + ((ε : ℂ) + b) * j) / M) *
            appellPsi M 1 0 ε' (ε + a) (ε + b) τ z₁ z₂ t :=
  appellPsi_one_zero_S_transform hM ε ε' j k
    (by rcases hε with rfl | rfl <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩])
    (by rcases hε' with rfl | rfl <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩])
    hj hk hτ z₁ z₂ t hz₁ hz₂

/-- **Lemma 2.1 2) (`\label{n4:lemma:2022-1207a}`, `main.tex:418–423`)**: modular
$T$-transformation $\tau \mapsto \tau + 1$ of $\Psi^{[M, 1; 0; \varepsilon]}_{j, k; \varepsilon'}$
(both unreduced $\varepsilon + \varepsilon'$ and $\bmod 1$ reduced form). -/
theorem lemma_2_1_2_T_transform {M : ℕ} (hM : 0 < M) (ε ε' j k : ℝ)
    (hε : ε = 0 ∨ ε = 1 / 2) (hε' : ε' = 0 ∨ ε' = 1 / 2)
    (hj : ∃ n₁ : ℤ, j - ε' = n₁) (hk : ∃ n₂ : ℤ, k - ε' = n₂)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ t : ℂ)
    (hz₁ : z₁ + j * τ + (ε + ε') ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - (ε + ε') ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 0 ε j k (τ + 1) z₁ z₂ t =
        cexp (2 * π * I * j * k / M) * appellPsi M 1 0 (ε + ε') j k τ z₁ z₂ t ∧
      appellPsi M 1 0 ε j k (τ + 1) z₁ z₂ t =
        cexp (2 * π * I * j * k / M) *
          appellPsi M 1 0 (if ε = ε' then 0 else 1 / 2) j k τ z₁ z₂ t :=
  ⟨appellPsi_one_zero_T_transform hM ε ε' j k
      (by rcases hε' with rfl | rfl <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩])
      hj hk hτ z₁ z₂ t hz₁ hz₂,
   appellPsi_one_zero_T_transform_half hM ε ε' j k hε hε' hj hk hτ z₁ z₂ t hz₁ hz₂⟩

/-- **Lemma 2.2 1) (`\label{lemma:2022-1021a}`, `main.tex:435–440`)**: lattice shift
$(j, k) \mapsto (j + a M, k + b M)$ in $\Psi^{[M, 1; 0; \varepsilon]}_{j, k}$. -/
theorem lemma_2_2_1_lattice_shift {M : ℕ} (hM : 0 < M) (ε j k : ℝ) (a b : ℤ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ : ℂ)
    (hz₁ : z₁ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₂ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 0 ε (j + a * M) (k + b * M) τ z₁ z₂ 0 =
      cexp (2 * π * I * ((a : ℂ) - b) * ε) * appellPsi M 1 0 ε j k τ z₁ z₂ 0 :=
  appellPsi_one_zero_add_int_mul hM ε j k a b hτ z₁ z₂ 0 hz₁ hz₂

/-- **Lemma 2.2 2) (`\label{lemma:2022-1021a}`, `main.tex:442–445`)**: combined negation and swap
symmetry $\Psi^{[M, 1; 0; \varepsilon]}_{j, k}(\tau, -z_1, -z_2, 0) =
-\Psi^{[M, 1; 0; \varepsilon]}_{-k, -j}(\tau, z_2, z_1, 0)$. -/
theorem lemma_2_2_2_neg_swap {M : ℕ} (hM : 0 < M) (ε j k : ℝ)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ : ℂ)
    (hz₁ : -z₁ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : -z₂ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 0 ε j k τ (-z₁) (-z₂) 0 = -appellPsi M 1 0 ε (-k) (-j) τ z₂ z₁ 0 :=
  appellPsi_one_zero_neg_pair_swap hM ε j k hτ z₁ z₂ 0 hz₁ hz₂

/-- **Lemma 2.2 3) (`\label{lemma:2022-1021a}`, `main.tex:449–452`)**: swap symmetry
$\Psi^{[M, 1; 0; \varepsilon]}_{j, k}(\tau, z_2, z_1, 0) =
\Psi^{[M, 1; 0; \varepsilon]}_{k, j}(\tau, z_1, z_2, 0)$ for $\varepsilon \in \{0, 1/2\}$. -/
theorem lemma_2_2_3_swap {M : ℕ} (hM : 0 < M) (ε j k : ℝ) (hε : ε = 0 ∨ ε = 1 / 2)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ : ℂ)
    (hz₁ : z₂ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : z₁ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 0 ε j k τ z₂ z₁ 0 = appellPsi M 1 0 ε k j τ z₁ z₂ 0 :=
  appellPsi_one_zero_swap hM ε j k
    (by rcases hε with rfl | rfl <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩])
    hτ z₁ z₂ 0 hz₁ hz₂

/-- **Lemma 2.2 4) (`\label{lemma:2022-1021a}`, `main.tex:456–459`)**: negation symmetry
$\Psi^{[M, 1; 0; \varepsilon]}_{j, k}(\tau, -z_1, -z_2, 0) =
-\Psi^{[M, 1; 0; \varepsilon]}_{-j, -k}(\tau, z_1, z_2, 0)$ for $\varepsilon \in \{0, 1/2\}$. -/
theorem lemma_2_2_4_neg_pair {M : ℕ} (hM : 0 < M) (ε j k : ℝ) (hε : ε = 0 ∨ ε = 1 / 2)
    {τ : ℂ} (hτ : 0 < τ.im) (z₁ z₂ : ℂ)
    (hz₁ : -z₁ + j * τ + ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice)
    (hz₂ : -z₂ + k * τ - ε ∉
      (UpperHalfPlane.periodPair ⟨(M : ℂ) * τ, im_natCast_mul_pos hM hτ⟩).lattice) :
    appellPsi M 1 0 ε j k τ (-z₁) (-z₂) 0 = -appellPsi M 1 0 ε (-j) (-k) τ z₁ z₂ 0 :=
  appellPsi_one_zero_neg_pair hM ε j k
    (by rcases hε with rfl | rfl <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩])
    hτ z₁ z₂ 0 hz₁ hz₂

/-- **Note 2.1 (`\label{n4:note:2022-1223a}`, `main.tex:502–512`)**: fundamental difference
identity $\Phi^{(A(1|1))[m, s]} - \Phi^{(A(1|1))[m, s+1]} = \Phi^{[m, s]}$. -/
theorem note_2_1_appellA11Phi_sub_succ {m : ℝ} (hm : 0 < m) (s : ℝ) {τ : ℂ} (hτ : 0 < τ.im)
    (z₁ z₂ t : ℂ) :
    appellA11Phi m s τ z₁ z₂ t - appellA11Phi m (s + 1) τ z₁ z₂ t = appellPhi m s τ z₁ z₂ t :=
  appellA11Phi_sub_add_one hm s hτ z₁ z₂ t

/-! ### Section 3: Integrable $\widehat{A}(1,1)$-Modules and Characters (`main.tex:560–913`) -/

/-- Wakimoto's level notation $K(m) := -m$ (`Eq. 3.1`, `main.tex:611`). -/
def levelK (m : ℂ) : ℂ := -m

/-- Atypicality of $\Lambda^{[K(m), m_2]}$ with respect to $\alpha_1$ and $\alpha_3$
(`main.tex:619–621`). -/
theorem atypicality_integrableWeight (m m₂ : ℂ) :
    bilinearForm (integrableWeight m m₂ + rho) alpha1 = 0 ∧
      bilinearForm (integrableWeight m m₂ + rho) alpha3 = 0 :=
  ⟨bilinearForm_integrableWeight_add_rho_alpha1 m m₂,
   bilinearForm_integrableWeight_add_rho_alpha3 m m₂⟩

/-- **Lemma 3.1 (`\label{n4:lemma:2022-1206a}`, `main.tex:627–632`)**: $\Lambda^{[K(m), m_2]}$ is
integrable with respect to $\alpha_2$ and $\delta - \alpha_2$ iff $m, m_2 \in \mathbb{Z}_{\ge 0}$
with $m_2 \le m$. -/
theorem lemma_3_1_integrable_iff (m m₂ : ℂ) :
    IsIntegrableAt (integrableWeight m m₂) alpha2 ∧
        IsIntegrableAt (integrableWeight m m₂) (delta - alpha2) ↔
      ∃ m' m₂' : ℕ, (m' : ℂ) = m ∧ (m₂' : ℂ) = m₂ ∧ m₂' ≤ m' :=
  isIntegrable_integrableWeight_iff m m₂

/-- Individual $j$-th summand of the Kac-translation sum $F^{(\pm)}_{\Lambda^{[K(m), m_2]} + \rho}$
evaluated at $h \in \mathfrak{h}$ (`Eq. 3.2a–b`, `main.tex:691–700`). -/
def integrableSumTerm (sign : Bool) (m m₂ : ℂ) (h : Cartan) (j : ℤ) : ℂ :=
  let tj := kacTrans ((j : ℂ) • alpha2Coroot) (by simp)
  cexp (bilinearForm (tj (integrableWeight m m₂ + rho)) h) /
    ((1 + (if sign then (1 : ℂ) else -1) * cexp (-bilinearForm (tj alpha1) h)) *
      (1 + (if sign then (1 : ℂ) else -1) * cexp (-bilinearForm (tj alpha3) h)))

/-- Bilateral Kac-translation sum $F^{(\pm)}_{\Lambda^{[K(m), m_2]} + \rho}(h)$
(`Eq. 3.2a–b`, `main.tex:691–700`). -/
def integrableSumF (sign : Bool) (m m₂ : ℂ) (h : Cartan) : ℂ :=
  ∑' j : ℤ, integrableSumTerm sign m m₂ h j

/-- **Note 3.1 1)(i) & 2)(i) (`\label{note:2022-1012e}`, `main.tex:748–753, 764–769`)**: explicit
series expansion of $F^{(\pm)}_{\Lambda^{[K(m), m_2]} + \rho}(h)$ with $q = e^{-\delta(h)}$. -/
theorem note_3_1_i (sign : Bool) (m m₂ : ℂ) (h : Cartan) :
    integrableSumF sign m m₂ h =
      cexp (-m * bilinearForm Lambda0 h) *
        ∑' j : ℤ,
          (cexp (bilinearForm ((m * j) • alpha2 - ((m₂ + 1) / 2) • (alpha1 + alpha3)) h) *
            cexp (-bilinearForm delta h * (m * (j : ℂ) ^ 2 + (m₂ + 1) * j))) /
            ((1 + (if sign then (1 : ℂ) else -1) *
                (cexp (-bilinearForm alpha1 h) * cexp (-bilinearForm delta h * j))) *
              (1 + (if sign then (1 : ℂ) else -1) *
                (cexp (-bilinearForm alpha3 h) * cexp (-bilinearForm delta h * j)))) := by
  rw [integrableSumF, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  dsimp only [integrableSumTerm]
  rw [kacTrans_smul_alpha2Coroot_integrableWeight_add_rho,
    kacTrans_smul_alpha2Coroot_alpha1, kacTrans_smul_alpha2Coroot_alpha3]
  have hnum :
      cexp (bilinearForm (-m • Lambda0 + (m * j) • alpha2 -
          ((m₂ + 1) / 2) • (alpha1 + alpha3) - (m * (j : ℂ) ^ 2 + (m₂ + 1) * j) • delta) h) =
        cexp (-m * bilinearForm Lambda0 h) *
          (cexp (bilinearForm ((m * j) • alpha2 - ((m₂ + 1) / 2) • (alpha1 + alpha3)) h) *
            cexp (-bilinearForm delta h * (m * (j : ℂ) ^ 2 + (m₂ + 1) * j))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp; ring
  have hd1 : cexp (-bilinearForm (alpha1 + (j : ℂ) • delta) h) =
      cexp (-bilinearForm alpha1 h) * cexp (-bilinearForm delta h * j) := by
    rw [← Complex.exp_add]; congr 1; simp; ring
  have hd3 : cexp (-bilinearForm (alpha3 + (j : ℂ) • delta) h) =
      cexp (-bilinearForm alpha3 h) * cexp (-bilinearForm delta h * j) := by
    rw [← Complex.exp_add]; congr 1; simp; ring
  rw [hnum, hd1, hd3, mul_div_assoc]

/-- **Note 3.1 1)(ii) & 2)(ii) (`\label{note:2022-1012e}`, `main.tex:754–760, 770–776`)**: explicit
series expansion of $(r_{\alpha_2} F^{(\pm)}_{\Lambda^{[K(m), m_2]} + \rho})(h) =
F^{(\pm)}_{\Lambda^{[K(m), m_2]} + \rho}(r_{\alpha_2}(h))$. -/
theorem note_3_1_ii (sign : Bool) (m m₂ : ℂ) (h : Cartan) :
    integrableSumF sign m m₂ (rAlpha2 h) =
      cexp (-m * bilinearForm Lambda0 h) *
        ∑' j : ℤ,
          (cexp (bilinearForm (-(m * j) • alpha2 -
              ((m₂ + 1) / 2) • (alpha1 + (2 : ℂ) • alpha2 + alpha3)) h) *
            cexp (-bilinearForm delta h * (m * (j : ℂ) ^ 2 + (m₂ + 1) * j))) /
            ((1 + (if sign then (1 : ℂ) else -1) *
                (cexp (-bilinearForm (alpha1 + alpha2) h) * cexp (-bilinearForm delta h * j))) *
              (1 + (if sign then (1 : ℂ) else -1) *
                (cexp (-bilinearForm (alpha2 + alpha3) h) *
                  cexp (-bilinearForm delta h * j)))) := by
  rw [note_3_1_i]
  congr 1
  · congr 1; simp
  · refine tsum_congr fun j ↦ ?_
    have hn : bilinearForm ((m * j) • alpha2 - ((m₂ + 1) / 2) • (alpha1 + alpha3)) (rAlpha2 h) =
        bilinearForm (-(m * j) • alpha2 -
          ((m₂ + 1) / 2) • (alpha1 + (2 : ℂ) • alpha2 + alpha3)) h := by simp; ring
    have hd : bilinearForm delta (rAlpha2 h) = bilinearForm delta h := by simp
    have h1 : bilinearForm alpha1 (rAlpha2 h) = bilinearForm (alpha1 + alpha2) h := by simp; ring
    have h3 : bilinearForm alpha3 (rAlpha2 h) = bilinearForm (alpha2 + alpha3) h := by simp; ring
    rw [hn, hd, h1, h3]

/-- **Note 3.2 (`\label{n4:note:2022-1203a}`, `main.tex:808–823`)**: root exponentials on
`coord τ z₁ z₂ t` and quadratic norm `(finiteCoord z₁ z₂ | finiteCoord z₁ z₂) = -2 z₁ z₂`. -/
theorem note_3_2 (τ z₁ z₂ t : ℂ) :
    let h := coord τ z₁ z₂ t
    cexp (-bilinearForm alpha1 h) = cexp (2 * π * I * z₁) ∧
      cexp (-bilinearForm alpha3 h) = cexp (2 * π * I * z₁) ∧
      cexp (-bilinearForm (alpha1 + alpha2) h) = cexp (-2 * π * I * z₂) ∧
      cexp (-bilinearForm (alpha2 + alpha3) h) = cexp (-2 * π * I * z₂) ∧
      cexp (-bilinearForm alpha2 h) = cexp (-2 * π * I * (z₁ + z₂)) ∧
      cexp (-bilinearForm (alpha1 + (2 : ℂ) • alpha2 + alpha3) h) = cexp (-4 * π * I * z₂) ∧
      bilinearForm (finiteCoord z₁ z₂) (finiteCoord z₁ z₂) = -2 * z₁ * z₂ :=
  ⟨exp_neg_alpha1_coord τ z₁ z₂ t,
   exp_neg_alpha3_coord τ z₁ z₂ t,
   exp_neg_alpha1_add_alpha2_coord τ z₁ z₂ t,
   exp_neg_alpha2_add_alpha3_coord τ z₁ z₂ t,
   exp_neg_alpha2_coord τ z₁ z₂ t,
   exp_neg_alpha1_add_two_alpha2_add_alpha3_coord τ z₁ z₂ t,
   bilinearForm_finiteCoord_self z₁ z₂⟩

/-- **Lemma 3.2 1)(i)–(ii) (`\label{lemma:2022-1014a}`, `main.tex:838–846`)**: for $m, m_2 \in
\mathbb{N}$, $F^{(+)}_{\Lambda^{[K(m), m_2]} + \rho}$ and its $r_{\alpha_2}$-reflection in Cartan
coordinates equal $(-1)^{m_2 + 1} \Phi_{1, 2}^{(A(1|1))[m, m_2 + 1]}(\tau, z_1 + \frac{1}{2},
z_2 + \frac{1}{2}, t)$. -/
theorem lemma_3_2_1 (m m₂ : ℕ) (τ z₁ z₂ t : ℂ) :
    integrableSumF true m m₂ (coord τ z₁ z₂ t) =
        (-1 : ℂ) ^ (m₂ + 1) *
          appellA11Phi1 m (m₂ + 1 : ℝ) τ (z₁ + 1 / 2) (z₂ + 1 / 2) t ∧
      integrableSumF true m m₂ (rAlpha2 (coord τ z₁ z₂ t)) =
        (-1 : ℂ) ^ (m₂ + 1) *
          appellA11Phi2 m (m₂ + 1 : ℝ) τ (z₁ + 1 / 2) (z₂ + 1 / 2) t := by
  have hpow : ∀ s : ℤ, cexp (π * I * s) = (-1 : ℂ) ^ s := fun s ↦ by
    rw [mul_comm (π * I), Complex.exp_int_mul, Complex.exp_pi_mul_I]
  constructor
  · symm
    rw [appellA11Phi1_def, note_3_1_i, bilinearForm_Lambda0_coord, ← mul_assoc,
      mul_comm ((-1 : ℂ) ^ (m₂ + 1)), mul_assoc, ← tsum_mul_left]
    congr 1
    · congr 1; push_cast; ring
    · refine tsum_congr fun j ↦ ?_
      rw [appellA11Term1_def, exp_neg_alpha1_coord, exp_neg_alpha3_coord,
        bilinearForm_delta_coord, ← mul_div_assoc]
      refine congrArg₂ (· / ·) ?_ ?_
      · have hlin : bilinearForm (((m : ℂ) * j) • alpha2 -
            (((m₂ : ℂ) + 1) / 2) • (alpha1 + alpha3)) (coord τ z₁ z₂ t) =
            2 * π * I * ((m : ℂ) * j * (z₁ + z₂) + (m₂ + 1 : ℂ) * z₁) := by
          simp [coord_def]; ring
        have hexp_split :
            cexp (2 * π * I * ((m : ℝ) * (j : ℂ) * (z₁ + 1 / 2 + (z₂ + 1 / 2)) +
                ((m₂ + 1 : ℝ) : ℂ) * (z₁ + 1 / 2)) +
              2 * π * I * ((m : ℝ) * (j : ℂ) ^ 2 + ((m₂ + 1 : ℝ) : ℂ) * j) * τ) =
            cexp (↑((m : ℤ) * j) * (2 * π * I)) * cexp (π * I * ↑((m₂ + 1 : ℕ) : ℤ)) *
              cexp (2 * π * I * ((m : ℂ) * j * (z₁ + z₂) + (m₂ + 1 : ℂ) * z₁)) *
              cexp (-(-2 * π * I * τ) * ((m : ℂ) * (j : ℂ) ^ 2 + ((m₂ : ℂ) + 1) * j)) := by
          simp_rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hlin, hexp_split, Complex.exp_int_mul_two_pi_mul_I, one_mul,
          hpow ((m₂ + 1 : ℕ) : ℤ), zpow_natCast,
          ← mul_assoc ((-1 : ℂ) ^ (m₂ + 1)), ← mul_assoc ((-1 : ℂ) ^ (m₂ + 1)),
          ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      · have hexp_d : cexp (2 * π * I * (z₁ + 1 / 2 + (j : ℂ) * τ)) =
            -(cexp (2 * π * I * z₁) * cexp (-(-2 * π * I * τ) * j)) := by
          rw [show 2 * π * I * (z₁ + 1 / 2 + (j : ℂ) * τ) =
              (2 * π * I * z₁ + -(-2 * π * I * τ) * j) + π * I by ring,
            Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring
        rw [hexp_d]; simp only [↓reduceIte]; ring
  · symm
    rw [appellA11Phi2_def, note_3_1_ii, bilinearForm_Lambda0_coord, ← mul_assoc,
      mul_comm ((-1 : ℂ) ^ (m₂ + 1)), mul_assoc, ← tsum_mul_left]
    congr 1
    · congr 1; push_cast; ring
    · refine tsum_congr fun j ↦ ?_
      rw [appellA11Term2_def, exp_neg_alpha1_add_alpha2_coord, exp_neg_alpha2_add_alpha3_coord,
        bilinearForm_delta_coord, ← mul_div_assoc]
      refine congrArg₂ (· / ·) ?_ ?_
      · have hlin : bilinearForm (-((m : ℂ) * j) • alpha2 -
            (((m₂ : ℂ) + 1) / 2) • (alpha1 + (2 : ℂ) • alpha2 + alpha3)) (coord τ z₁ z₂ t) =
            2 * π * I * (-(m : ℂ) * j * (z₁ + z₂) - (m₂ + 1 : ℂ) * z₂) := by
          simp [coord_def]; ring
        have hexp_split :
            cexp (2 * π * I * (-(m : ℝ) * (j : ℂ) * (z₁ + 1 / 2 + (z₂ + 1 / 2)) -
                ((m₂ + 1 : ℝ) : ℂ) * (z₂ + 1 / 2)) +
              2 * π * I * ((m : ℝ) * (j : ℂ) ^ 2 + ((m₂ + 1 : ℝ) : ℂ) * j) * τ) =
            cexp (↑(-(m : ℤ) * j) * (2 * π * I)) * cexp (π * I * ↑(-(m₂ + 1 : ℤ))) *
              cexp (2 * π * I * (-(m : ℂ) * j * (z₁ + z₂) - (m₂ + 1 : ℂ) * z₂)) *
              cexp (-(-2 * π * I * τ) * ((m : ℂ) * (j : ℂ) ^ 2 + ((m₂ : ℂ) + 1) * j)) := by
          simp_rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hlin, hexp_split, Complex.exp_int_mul_two_pi_mul_I, one_mul, hpow (-(m₂ + 1 : ℤ))]
        have hzpow : (-1 : ℂ) ^ (m₂ + 1) * (-1 : ℂ) ^ (-(m₂ + 1 : ℤ)) = 1 := by
          rw [← zpow_natCast ((-1 : ℂ)) (m₂ + 1), ← zpow_add₀ (by norm_num),
            Nat.cast_add, Nat.cast_one, add_neg_cancel, zpow_zero]
        rw [← mul_assoc ((-1 : ℂ) ^ (m₂ + 1)), ← mul_assoc ((-1 : ℂ) ^ (m₂ + 1)), hzpow, one_mul]
      · have hexp_d : cexp (2 * π * I * (-(z₂ + 1 / 2) + (j : ℂ) * τ)) =
            -(cexp (-2 * π * I * z₂) * cexp (-(-2 * π * I * τ) * j)) := by
          rw [show 2 * π * I * (-(z₂ + 1 / 2) + (j : ℂ) * τ) =
              (-2 * π * I * z₂ + -(-2 * π * I * τ) * j) + π * I * (-1 : ℤ) by push_cast; ring,
            Complex.exp_add, Complex.exp_add, hpow (-1)]
          norm_num
        rw [hexp_d]; simp only [↓reduceIte]; ring

/-- **Lemma 3.2 2)(i)–(ii) (`\label{lemma:2022-1014a}`, `main.tex:849–855`)**: for $m, m_2 \in
\mathbb{N}$, $F^{(-)}_{\Lambda^{[K(m), m_2]} + \rho}$ and its $r_{\alpha_2}$-reflection in Cartan
coordinates equal $\Phi_{1, 2}^{(A(1|1))[m, m_2 + 1]}(\tau, z_1, z_2, t)$. -/
theorem lemma_3_2_2 (m m₂ : ℕ) (τ z₁ z₂ t : ℂ) :
    integrableSumF false m m₂ (coord τ z₁ z₂ t) =
        appellA11Phi1 m (m₂ + 1 : ℝ) τ z₁ z₂ t ∧
      integrableSumF false m m₂ (rAlpha2 (coord τ z₁ z₂ t)) =
        appellA11Phi2 m (m₂ + 1 : ℝ) τ z₁ z₂ t := by
  constructor
  · rw [note_3_1_i, appellA11Phi1_def, bilinearForm_Lambda0_coord]
    congr 1
    · congr 1; push_cast; ring
    · refine tsum_congr fun j ↦ ?_
      rw [appellA11Term1_def, exp_neg_alpha1_coord, exp_neg_alpha3_coord,
        bilinearForm_delta_coord]
      refine congrArg₂ (· / ·) ?_ ?_
      · rw [← Complex.exp_add]; congr 1; simp [coord_def]; ring
      · rw [show 2 * π * I * (z₁ + (j : ℂ) * τ) = 2 * π * I * z₁ + -(-2 * π * I * τ) * j by ring,
          Complex.exp_add]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · rw [note_3_1_ii, appellA11Phi2_def, bilinearForm_Lambda0_coord]
    congr 1
    · congr 1; push_cast; ring
    · refine tsum_congr fun j ↦ ?_
      rw [appellA11Term2_def, exp_neg_alpha1_add_alpha2_coord, exp_neg_alpha2_add_alpha3_coord,
        bilinearForm_delta_coord]
      refine congrArg₂ (· / ·) ?_ ?_
      · rw [← Complex.exp_add]; congr 1; simp [coord_def]; ring
      · rw [show 2 * π * I * (-z₂ + (j : ℂ) * τ) =
            -2 * π * I * z₂ + -(-2 * π * I * τ) * j by ring,
          Complex.exp_add]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- **Lemma 3.3 (Repaired, `\label{lemma:2022-1120a}`, `main.tex:894–912`)**: for integers
$m > 0$, $0 \le m_2 \le m$, and $(\tau, z_1, z_2) \in \mathcal{C}_{\mathrm{WK}}$, the
$\widehat{\mathfrak{psl}}(2\mid 2)$ character and supercharacter numerators (with denominator
`a11Denom`) of $L(\Lambda^{[K(m), m_2]}; 0)$ equal
$(-1)^{m_2 + 1} \Phi^{(A(1|1))[m, m_2 + 1]}(\tau, z_1 + \frac{1}{2}, z_2 + \frac{1}{2}, t)$
and $\Phi^{(A(1|1))[m, m_2 + 1]}(\tau, z_1, z_2, t)$, matching
$F^{(\pm)}_{\Lambda + \rho} - r_{\alpha_2}(F^{(\pm)}_{\Lambda + \rho})$ (adding the sharp
`0 < m` hypothesis since `main.tex:896` stated $m \ge 0$, refuted at $m = 0$ by
`not_lemma_3_3_verbatim` in `Counterexamples.lean`). -/
theorem lemma_3_3_integrable_character_repaired (m m₂ : ℕ) (hm : 0 < m) (hm₂ : m₂ ≤ m)
    {τ z₁ z₂ : ℂ} (hcone : InWeylKacCone τ z₁ z₂) (t : ℂ) :
    (a11Denom true τ z₁ z₂ *
        a11Char true (a11IrredGrading (integrableWeight m m₂) 0) (coord τ z₁ z₂ t) =
      (-1 : ℂ) ^ (m₂ + 1) *
        appellA11Phi m (m₂ + 1 : ℝ) τ (z₁ + 1 / 2) (z₂ + 1 / 2) t) ∧
    (a11Denom false τ z₁ z₂ *
        a11Char false (a11IrredGrading (integrableWeight m m₂) 0) (coord τ z₁ z₂ t) =
      appellA11Phi m (m₂ + 1 : ℝ) τ z₁ z₂ t) ∧
    (integrableSumF true m m₂ (coord τ z₁ z₂ t) -
        integrableSumF true m m₂ (rAlpha2 (coord τ z₁ z₂ t)) =
      (-1 : ℂ) ^ (m₂ + 1) *
        appellA11Phi m (m₂ + 1 : ℝ) τ (z₁ + 1 / 2) (z₂ + 1 / 2) t) ∧
    (integrableSumF false m m₂ (coord τ z₁ z₂ t) -
        integrableSumF false m m₂ (rAlpha2 (coord τ z₁ z₂ t)) =
      appellA11Phi m (m₂ + 1 : ℝ) τ z₁ z₂ t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using kac_wakimoto_a11_admissible_character m m₂ hm hm₂ hcone t true
  · simpa using kac_wakimoto_a11_admissible_character m m₂ hm hm₂ hcone t false
  · rw [(lemma_3_2_1 m m₂ τ z₁ z₂ t).1, (lemma_3_2_1 m m₂ τ z₁ z₂ t).2, appellA11Phi_def, mul_sub]
  · rw [(lemma_3_2_2 m m₂ τ z₁ z₂ t).1, (lemma_3_2_2 m m₂ τ z₁ z₂ t).2, appellA11Phi_def]

/-! ### Section 4: Principal Admissible Modules of $\widehat{A}(1,1)$ (`main.tex:916–1625`) -/

/-- **Equation (4.2) (`main.tex:969–997`)**: $\Pi^{(M)(\heartsuit)}_{k_1, k_2} =
t_\beta \overline{y}(\Pi^{(M)(\mathrm{I})}_{0, 0})$ for all $\heartsuit \in \{\mathrm{I},
\mathrm{II}, \mathrm{III}, \mathrm{IV}\}$. -/
theorem admissibleSimpleRoots_eq_image (tp : AdmissibleType) (M : ℕ) (k₁ k₂ : ℤ) (i : Fin 4) :
    tp.admissibleTransform k₁ k₂ (baseSimpleRoots M i) = tp.simpleRoots M k₁ k₂ i :=
  tp.admissibleTransform_baseSimpleRoots M k₁ k₂ i

/-- **Note 4.1 (Repaired, `\label{note:Vol.325p.73}`, `main.tex:1007–1051`)**: exact formulas for
$\overline{y}^{-1}(z)$ and $\overline{y}^{-1}(z + \tau\beta)$ across $\heartsuit \in
\{\mathrm{I}, \mathrm{II}, \mathrm{III}, \mathrm{IV}\}$ (repairing the `(II)`/`(IV)` transposition;
see `not_note_4_1_II_verbatim` and `not_note_4_1_IV_verbatim` in `Counterexamples.lean`). -/
theorem note_4_1_repaired (tp : AdmissibleType) (k₁ k₂ τ z₁ z₂ : ℂ) :
    (tp.weylElem.symm (finiteCoord z₁ z₂) =
      match tp with
      | .I => finiteCoord z₁ z₂
      | .II => finiteCoord (-z₁) (-z₂)
      | .III => finiteCoord (-z₂) (-z₁)
      | .IV => finiteCoord z₂ z₁) ∧
    (tp.weylElem.symm (finiteCoord z₁ z₂ + τ • tp.shiftVec k₁ k₂) =
      match tp with
      | .I => finiteCoord (z₁ + k₁ * τ) (z₂ - (k₁ + k₂) * τ)
      | .II => finiteCoord (-z₁ + k₁ * τ) (-z₂ - (k₁ + k₂) * τ)
      | .III => finiteCoord (-z₂ + k₁ * τ) (-z₁ - (k₁ + k₂) * τ)
      | .IV => finiteCoord (z₂ + k₁ * τ) (z₁ - (k₁ + k₂) * τ)) :=
  ⟨tp.weylElem_symm_finiteCoord z₁ z₂,
   tp.weylElem_symm_finiteCoord_add_smul_shiftVec k₁ k₂ τ z₁ z₂⟩

/-- **Lemma 4.1 (`\label{lemma:Vol.325p.74}`, `main.tex:1058–1102`)**: explicit coordinate form of
$(M\tau, \overline{y}^{-1}(z + \tau\beta), \frac{1}{M}(t + (z\mid\beta) + \frac{\tau|\beta|^2}{2}))$
for $\heartsuit \in \{\mathrm{I}, \mathrm{II}, \mathrm{III}, \mathrm{IV}\}$. -/
theorem lemma_4_1_admissibleCoord (tp : AdmissibleType) (M k₁ k₂ τ z₁ z₂ t : ℂ) :
    tp.admissibleCoord M k₁ k₂ τ z₁ z₂ t =
      coord (M * τ) (tp.admissibleW1 k₁ τ z₁ z₂) (tp.admissibleW2 k₁ k₂ τ z₁ z₂)
        (tp.admissibleT M k₁ k₂ τ z₁ z₂ t) ∧
    tp.admissibleCoord M k₁ k₂ τ z₁ z₂ t =
      match tp with
      | .I => coord (M * τ) (z₁ + k₁ * τ) (z₂ - (k₁ + k₂) * τ)
          ((t + (k₁ + k₂) * z₁ - k₁ * z₂ + k₁ * (k₁ + k₂) * τ) / M)
      | .II => coord (M * τ) (-z₁ + k₁ * τ) (-z₂ - (k₁ + k₂) * τ)
          ((t - (k₁ + k₂) * z₁ + k₁ * z₂ + k₁ * (k₁ + k₂) * τ) / M)
      | .III => coord (M * τ) (-z₂ + k₁ * τ) (-z₁ - (k₁ + k₂) * τ)
          ((t + k₁ * z₁ - (k₁ + k₂) * z₂ + k₁ * (k₁ + k₂) * τ) / M)
      | .IV => coord (M * τ) (z₂ + k₁ * τ) (z₁ - (k₁ + k₂) * τ)
          ((t - k₁ * z₁ + (k₁ + k₂) * z₂ + k₁ * (k₁ + k₂) * τ) / M) :=
  ⟨tp.admissibleCoord_eq_coord M k₁ k₂ τ z₁ z₂ t,
   tp.admissibleCoord_eq M k₁ k₂ τ z₁ z₂ t⟩

/-- **Note 4.2 (`\label{note:2022-1128d}`, `main.tex:1113–1137`)**: pairings of
$t_\beta\overline{y}(\alpha_1 + \alpha_3)$, $\overline{y}(\alpha_1 + \alpha_3)$, and $\beta$ with
$\alpha_2$. -/
theorem note_4_2 (tp : AdmissibleType) (k₁ k₂ : ℂ) :
    bilinearForm (tp.admissibleTransform k₁ k₂ (alpha1 + alpha3)) alpha2 =
        bilinearForm (tp.weylElem (alpha1 + alpha3)) alpha2 ∧
      bilinearForm (tp.weylElem (alpha1 + alpha3)) alpha2 =
        (if tp = .I ∨ tp = .IV then 2 else -2) ∧
      bilinearForm (tp.shiftVec k₁ k₂) alpha2 =
        (if tp = .I ∨ tp = .IV then -k₂ else k₂) :=
  ⟨(tp.bilinearForm_admissibleTransform_alpha1_add_alpha3_alpha2 k₁ k₂).trans
      tp.bilinearForm_weylElem_alpha1_add_alpha3_alpha2.symm,
   tp.bilinearForm_weylElem_alpha1_add_alpha3_alpha2,
   tp.bilinearForm_shiftVec_alpha2 k₁ k₂⟩

/-- **Note 4.3 (`\label{note:2022-1128c}`, `main.tex:1143–1166`)**: pairings of
$t_\beta\overline{y}(\alpha_1 + \alpha_3)$, $\overline{y}(\alpha_1 + \alpha_3)$, and $\beta$ with
$\theta$. -/
theorem note_4_3 (tp : AdmissibleType) (k₁ k₂ : ℂ) :
    bilinearForm (tp.admissibleTransform k₁ k₂ (alpha1 + alpha3)) theta =
        bilinearForm (tp.weylElem (alpha1 + alpha3)) theta ∧
      bilinearForm (tp.weylElem (alpha1 + alpha3)) theta =
        (if tp = .I ∨ tp = .III then 2 else -2) ∧
      bilinearForm (tp.shiftVec k₁ k₂) theta =
        (if tp = .I ∨ tp = .III then -(2 * k₁ + k₂) else 2 * k₁ + k₂) :=
  ⟨(tp.bilinearForm_admissibleTransform_alpha1_add_alpha3_theta k₁ k₂).trans
      tp.bilinearForm_weylElem_alpha1_add_alpha3_theta.symm,
   tp.bilinearForm_weylElem_alpha1_add_alpha3_theta,
   tp.bilinearForm_shiftVec_theta k₁ k₂⟩

private lemma inWeylKacCone_admissible (tp : AdmissibleType) {M : ℕ} {k₁ k₂ : ℤ}
    (hrange : tp.paramRange M k₁ k₂) {τ z₁ z₂ : ℂ} (hcone : InWeylKacCone τ z₁ z₂) :
    InWeylKacCone (M * τ) (tp.admissibleW1 k₁ τ z₁ z₂) (tp.admissibleW2 k₁ k₂ τ z₁ z₂) := by
  rw [inWeylKacCone_iff] at hcone ⊢
  obtain ⟨hz1, hz12, hdiff⟩ := hcone
  have hτ : 0 < τ.im := by linarith
  have hMτ : ((M : ℂ) * τ).im = (M : ℝ) * τ.im := by
    rw [show (M : ℂ) * τ = ((M : ℝ) : ℂ) * τ by push_cast; rfl, Complex.im_ofReal_mul]
  have hk1τ : ((k₁ : ℂ) * τ).im = (k₁ : ℝ) * τ.im := by
    rw [show (k₁ : ℂ) * τ = ((k₁ : ℝ) : ℂ) * τ by push_cast; rfl, Complex.im_ofReal_mul]
  have hk12τ : (((k₁ : ℂ) + (k₂ : ℂ)) * τ).im = ((k₁ : ℝ) + k₂) * τ.im := by
    rw [show ((k₁ : ℂ) + (k₂ : ℂ)) * τ = (((k₁ : ℝ) + k₂ : ℝ) : ℂ) * τ by push_cast; rfl,
      Complex.im_ofReal_mul]
  rw [AdmissibleType.paramRange_def] at hrange
  rw [hMτ]
  cases tp <;> simp only [AdmissibleType.admissibleW1_def, AdmissibleType.admissibleW2_def]
  · obtain ⟨hk1, hk2, hsum⟩ := hrange
    have hk1' : (0 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk1
    have hk2' : (0 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk2
    have hsum' : 2 * (k₁ : ℝ) + (k₂ : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast hsum
    rw [Complex.add_im, Complex.sub_im, hk1τ, hk12τ]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · obtain ⟨hk1, hk2, hsum⟩ := hrange
    have hk1' : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk1
    have hk2' : (1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk2
    have hsum' : 2 * (k₁ : ℝ) + (k₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hsum
    rw [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.neg_im, hk1τ, hk12τ]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · obtain ⟨hk1, hk2, hsum⟩ := hrange
    have hk1' : (0 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk1
    have hk2' : (1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk2
    have hsum' : 2 * (k₁ : ℝ) + (k₂ : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast hsum
    rw [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.neg_im, hk1τ, hk12τ]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · obtain ⟨hk1, hk2, hsum⟩ := hrange
    have hk1' : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk1
    have hk2' : (0 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk2
    have hsum' : 2 * (k₁ : ℝ) + (k₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hsum
    rw [Complex.add_im, Complex.sub_im, hk1τ, hk12τ]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Lemma 4.2 (`\label{lemma:2022-1018a}`, `main.tex:1227–1273`)**: for $M, m > 0$,
$0 \le m_2 \le m$, $\gcd(M, m) = 1$, $(\tau, z_1, z_2) \in \mathcal{C}_{\mathrm{WK}}$, and
$(M, k_1, k_2)$ in the admissible parameter range, conditional on
`KacWakimotoA11AdmissibleConjecture`, the $\widehat{\mathfrak{psl}}(2\mid 2)$ Weyl--Kac numerator
of the principal admissible module $L(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2}; 0)$ equals
that of the integrable module $L(\Lambda^{[K(m), m_2]}; 0)$ evaluated at
$(M\tau, w_1^\heartsuit, w_2^\heartsuit, t^\heartsuit)$. -/
theorem lemma_4_2_admissible_char_eq_integrable
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (tp : AdmissibleType) {M : ℕ} (m m₂ : ℕ) (k₁ k₂ : ℤ)
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m) (hm₂ : m₂ ≤ m)
    (hrange : tp.paramRange M k₁ k₂) {τ z₁ z₂ : ℂ} (hcone : InWeylKacCone τ z₁ z₂)
    (t : ℂ) (sign : Bool) :
    a11Denom sign τ z₁ z₂ *
        a11Char sign (a11IrredGrading (principalAdmissibleWeight tp M m m₂ k₁ k₂) 0)
          (coord τ z₁ z₂ t) =
      a11Denom sign (M * τ) (tp.admissibleW1 k₁ τ z₁ z₂) (tp.admissibleW2 k₁ k₂ τ z₁ z₂) *
        a11Char sign (a11IrredGrading (integrableWeight m m₂) 0)
          (tp.admissibleCoord M k₁ k₂ τ z₁ z₂ t) := by
  have hcone_adm := inWeylKacCone_admissible tp hrange hcone
  rw [kacWakimotoA11AdmissibleConjecture_def.mp hKW tp m m₂ k₁ k₂ hM hm hcop hm₂ hrange hcone
        t sign,
    tp.admissibleCoord_eq_coord,
    kac_wakimoto_a11_admissible_character m m₂ hm hm₂ hcone_adm
      (tp.admissibleT M k₁ k₂ τ z₁ z₂ t) sign]

/-- **Proposition 4.1 (`\label{n4:prop:2022-1212a}`, `main.tex:1283–1388`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, explicit untwisted $(\pm)$ $\widehat{\mathfrak{psl}}(2\mid 2)$
Weyl--Kac numerators of $L(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2}; 0)$ (for $M, m > 0$)
across all four admissible types $\heartsuit \in \{\mathrm{I}, \mathrm{II}, \mathrm{III},
\mathrm{IV}\}$ on $\mathcal{C}_{\mathrm{WK}}$ (`1)(i)–(iv)` for `sign = true`, `2)(i)–(iv)` for
`sign = false`). -/
theorem prop_4_1_admissible_char
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (tp : AdmissibleType) {M : ℕ} (m m₂ : ℕ) (k₁ k₂ : ℤ)
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m) (hm₂ : m₂ ≤ m)
    (hrange : tp.paramRange M k₁ k₂) {τ z₁ z₂ : ℂ} (hcone : InWeylKacCone τ z₁ z₂)
    (t : ℂ) (sign : Bool) :
    a11Denom sign τ z₁ z₂ *
        a11Char sign (a11IrredGrading (principalAdmissibleWeight tp M m m₂ k₁ k₂) 0)
          (coord τ z₁ z₂ t) =
      (if sign then (-1 : ℂ) ^ (m₂ + 1) else 1) *
        (match tp with
          | .I => cexp (-2 * π * I * m / M * (t + (k₁ + k₂) * z₁ - k₁ * z₂))
          | .II => cexp (-2 * π * I * m / M * (t - (k₁ + k₂) * z₁ + k₁ * z₂))
          | .III => cexp (-2 * π * I * m / M * (t + k₁ * z₁ - (k₁ + k₂) * z₂))
          | .IV => cexp (-2 * π * I * m / M * (t - k₁ * z₁ + (k₁ + k₂) * z₂))) *
        cexp (-2 * π * I * τ * ((m : ℂ) / M * k₁ * (k₁ + k₂))) *
        appellA11Phi m (m₂ + 1) (M * τ)
          (tp.admissibleW1 k₁ τ z₁ z₂ + if sign then 1 / 2 else 0)
          (tp.admissibleW2 k₁ k₂ τ z₁ z₂ + if sign then 1 / 2 else 0) 0 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [kacWakimotoA11AdmissibleConjecture_def.mp hKW tp m m₂ k₁ k₂ hM hm hcop hm₂ hrange hcone
        t sign]
  cases sign <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, one_mul]
  · rw [appellA11Phi_eq_exp_mul_zero]
    congr 1
    cases tp <;> simp only [AdmissibleType.admissibleT_def] <;> rw [← Complex.exp_add] <;>
      congr 1 <;> push_cast <;> field_simp [hM0] <;> ring
  · rw [appellA11Phi_eq_exp_mul_zero, ← mul_assoc ((-1 : ℂ) ^ (m₂ + 1)),
      mul_assoc ((-1 : ℂ) ^ (m₂ + 1)) _ (cexp _)]
    congr 1
    congr 1
    cases tp <;> simp only [AdmissibleType.admissibleT_def] <;> rw [← Complex.exp_add] <;>
      congr 1 <;> push_cast <;> field_simp [hM0] <;> ring

/-- **Proposition 4.2 (`\label{n4:prop:2022-1212b}`, `main.tex:1441–1574`)**: conditional on
`KacWakimotoA11AdmissibleConjecture`, explicit $w_0$-twisted $(\pm)$
$\widehat{\mathfrak{psl}}(2\mid 2)$ Weyl--Kac numerators of
$L(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2}; 0)$ (for $M, m > 0$) across all four
admissible types $\heartsuit \in \{\mathrm{I}, \mathrm{II}, \mathrm{III}, \mathrm{IV}\}$ on
$\mathcal{C}_{\mathrm{WK}}^{\mathrm{tw}}$ (`1)(i)–(iv)` for `sign = true`, `2)(i)–(iv)` for
`sign = false`). -/
theorem prop_4_2_admissible_char_tw
    (hKW : KacWakimotoA11AdmissibleConjecture)
    (tp : AdmissibleType) {M : ℕ} (m m₂ : ℕ) (k₁ k₂ : ℤ)
    (hM : 0 < M) (hm : 0 < m) (hcop : Nat.Coprime M m) (hm₂ : m₂ ≤ m)
    (hrange : tp.paramRange M k₁ k₂) {τ z₁ z₂ : ℂ} (hcone : InTwistedWeylKacCone τ z₁ z₂)
    (t : ℂ) (sign : Bool) :
    let shift : ℂ := if sign then 1 / 2 else 0
    a11DenomTw sign τ z₁ z₂ *
        a11CharTw sign (a11IrredGrading (principalAdmissibleWeight tp M m m₂ k₁ k₂) 0)
          (coord τ z₁ z₂ t) =
      (if sign then (-1 : ℂ) ^ (m₂ + 1) else 1) * cexp (-2 * π * I * m / M * t) *
        match tp with
        | .I =>
            cexp (2 * π * I * m / M * (-(k₁ - 1 / 2) * z₁ + (k₁ + k₂ + 1 / 2) * z₂)) *
              cexp (-2 * π * I * τ * ((m : ℂ) / M * (k₁ - 1 / 2) * (k₁ + k₂ + 1 / 2))) *
              appellA11Phi m (m₂ + 1) (M * τ)
                (-z₂ + (k₁ - 1 / 2) * τ + shift) (-z₁ - (k₁ + k₂ + 1 / 2) * τ + shift) 0
        | .II =>
            cexp (2 * π * I * m / M * ((k₁ + 1 / 2) * z₁ - (k₁ + k₂ - 1 / 2) * z₂)) *
              cexp (-2 * π * I * τ * ((m : ℂ) / M * (k₁ + 1 / 2) * (k₁ + k₂ - 1 / 2))) *
              appellA11Phi m (m₂ + 1) (M * τ)
                (z₂ + (k₁ + 1 / 2) * τ + shift) (z₁ - (k₁ + k₂ - 1 / 2) * τ + shift) 0
        | .III =>
            cexp (2 * π * I * m / M * (-(k₁ + k₂ - 1 / 2) * z₁ + (k₁ + 1 / 2) * z₂)) *
              cexp (-2 * π * I * τ * ((m : ℂ) / M * (k₁ + 1 / 2) * (k₁ + k₂ - 1 / 2))) *
              appellA11Phi m (m₂ + 1) (M * τ)
                (z₁ + (k₁ + 1 / 2) * τ + shift) (z₂ - (k₁ + k₂ - 1 / 2) * τ + shift) 0
        | .IV =>
            cexp (2 * π * I * m / M * ((k₁ + k₂ + 1 / 2) * z₁ - (k₁ - 1 / 2) * z₂)) *
              cexp (-2 * π * I * τ * ((m : ℂ) / M * (k₁ - 1 / 2) * (k₁ + k₂ + 1 / 2))) *
              appellA11Phi m (m₂ + 1) (M * τ)
                (-z₁ + (k₁ - 1 / 2) * τ + shift) (-z₂ - (k₁ + k₂ + 1 / 2) * τ + shift) 0 := by
  dsimp only
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hcone' : InWeylKacCone τ (-z₂ - τ / 2) (-z₁ - τ / 2) :=
    (inTwistedWeylKacCone_iff τ z₁ z₂).mp hcone
  rw [a11DenomTw_def, a11CharTw_def, w0_coord,
    prop_4_1_admissible_char hKW tp m m₂ k₁ k₂ hM hm hcop hm₂ hrange hcone'
      (t - (z₁ + z₂) / 2 - τ / 4) sign]
  cases tp <;>
    simp only [AdmissibleType.admissibleW1_def, AdmissibleType.admissibleW2_def] <;>
    (simp_rw [mul_assoc ((if sign then (-1 : ℂ) ^ (m₂ + 1) else 1))]
     congr 1
     simp_rw [← mul_assoc, ← Complex.exp_add]
     congr 1
     · congr 1; field_simp [hM0]; ring
     · congr 1 <;> ring)

/-- Explicit non-vacuity witness `(τ, z₁, z₂) = (2i, i/4, -i/2)` in the Weyl--Kac convergence cone
$\mathcal{C}_{\mathrm{WK}}$. -/
theorem weylKacCone_witness : InWeylKacCone (2 * I) (I / 4) (-I / 2) := by
  rw [inWeylKacCone_iff]
  simp only [Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one, Complex.im_ofNat,
    Complex.I_re, mul_zero, add_zero, Complex.div_ofNat_im, Complex.neg_im]
  norm_num

/-- Explicit non-vacuity witness `(τ, z₁, z₂) = (2i, -i/4, -3i/2)` in the $w_0$-twisted
Weyl--Kac convergence cone $\mathcal{C}_{\mathrm{WK}}^{\mathrm{tw}}$. -/
theorem twistedWeylKacCone_witness :
    InTwistedWeylKacCone (2 * I) (-I / 4) (-3 * I / 2) := by
  rw [inTwistedWeylKacCone_iff, inWeylKacCone_iff]
  simp only [Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.re_ofNat, Complex.I_im,
    mul_one, Complex.im_ofNat, Complex.I_re, mul_zero, add_zero, Complex.div_ofNat_im,
    Complex.neg_re, neg_zero]
  norm_num

/-- Explicit non-vacuity witnesses for `AdmissibleType.paramRange` across all four principal
admissible families `I`--`IV` (`M = 2` for `I, III`; `M = 3` for `II, IV`). -/
theorem admissibleParamRange_witnesses :
    AdmissibleType.I.paramRange 2 0 0 ∧
      AdmissibleType.II.paramRange 3 1 1 ∧
      AdmissibleType.III.paramRange 2 0 1 ∧
      AdmissibleType.IV.paramRange 3 1 0 := by
  simp [AdmissibleType.paramRange_def]

end Papers.arxiv_2301_04028
