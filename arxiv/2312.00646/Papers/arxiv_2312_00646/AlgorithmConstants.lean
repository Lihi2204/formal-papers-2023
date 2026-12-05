module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Behrendt, Matthew Longmire, Zachary
   I. Bell, Matthew Hale, "Distributed Asynchronous Discrete-Time Feedback Optimization",
   arXiv:2312.00646, https://arxiv.org/abs/2312.00646. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_00646/README.md.
-/

public import Papers.arxiv_2312_00646.Defs

/-!
# Convergence Rate Constants and Problem-Specialized Epoch Constants

Convergence-rate constants $D_\ell, E_\ell, F_\ell, G_\ell, c_\ell, \rho_\ell, a_0, b_0, b, d,
V_\ell, a_\ell, \gamma_{\max,\ell}$
and their `FeedbackProblem` specializations (`arXiv:2312.00646v1`, Section 5).

## Main declarations

- `Papers.arxiv_2312_00646.DConst`, `Papers.arxiv_2312_00646.EConst`,
  `Papers.arxiv_2312_00646.FConst`, `Papers.arxiv_2312_00646.GConst`,
  `Papers.arxiv_2312_00646.cConst`, `Papers.arxiv_2312_00646.rhoConst`,
  `Papers.arxiv_2312_00646.aZero`, `Papers.arxiv_2312_00646.bZero`,
  `Papers.arxiv_2312_00646.bConst`, `Papers.arxiv_2312_00646.dConst`,
  `Papers.arxiv_2312_00646.VConst`, `Papers.arxiv_2312_00646.gammaMax`, and `FeedbackProblem`
  specializations (`\label{eq:bigone_dande}`--`\label{eq:bigone_candrhoandbandd}`).

## Source correspondence

- `5-Convergence.tex` (`\label{eq:81}`,
  `\label{eq:bigone_dande}`--`\label{eq:bigone_candrhoandbandd}`)
- `arXiv:2312.00646v1`

## Formalization notes

In `5-Convergence.tex:171` (`\eqref{eq:bigone_a}`), the `+` operator between
$L_{J,\ell}\sigma_\ell(1 + \lVert C\rVert)$ and
$(M_{x,\ell} + M_{y,\ell}\lVert C\rVert) B \mathrm{diam}(\mathcal{X})$ is omitted in typesetting,
whereas `5-Convergence.tex:301` (`V_\ell`), `Lemmas/Thm2.tex:443-445`, and
`Lemmas/Thm2.tex:924-925` include the `+` sign; `aSeq` follows `VConst` with `+`.
-/

public section

open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Convergence Rate Constants (`\eqref{eq:bigone_dande}`--`\eqref{eq:bigone_candrhoandbandd}`)
-/

section Constants

/-- Descent coefficient $D_\ell = \frac{1}{2}(2 - \gamma_\ell((1 + B)L_{x,\ell} +
(1 + B N)\lVert C\rVert^2 L_{y,\ell}))$ (`\eqref{eq:bigone_dande}`). -/
noncomputable def DConst (N B : ℕ) (Lx Ly Cnorm γ : ℝ) : ℝ :=
  (2 - γ * ((1 + (B : ℝ)) * Lx + (1 + (B : ℝ) * (N : ℝ)) * Cnorm ^ 2 * Ly)) / 2

theorem DConst_def (N B : ℕ) (Lx Ly Cnorm γ : ℝ) :
    DConst N B Lx Ly Cnorm γ =
      (2 - γ * ((1 + (B : ℝ)) * Lx + (1 + (B : ℝ) * (N : ℝ)) * Cnorm ^ 2 * Ly)) / 2 := by rfl

/-- Delayed-step perturbation coefficient $E_\ell = \frac{1}{2} N B (L_{x,\ell} +
L_{y,\ell} N \lVert C\rVert^2)$ (`\eqref{eq:bigone_dande}`). -/
noncomputable def EConst (N B : ℕ) (Lx Ly Cnorm : ℝ) : ℝ :=
  (N : ℝ) * (B : ℝ) * (Lx + Ly * (N : ℝ) * Cnorm ^ 2) / 2

theorem EConst_def (N B : ℕ) (Lx Ly Cnorm : ℝ) :
    EConst N B Lx Ly Cnorm = (N : ℝ) * (B : ℝ) * (Lx + Ly * (N : ℝ) * Cnorm ^ 2) / 2 := by rfl

/-- Polynomial constant $F_\ell$ from `\eqref{eq:bigone_f}`. -/
noncomputable def FConst (N B m : ℕ) (Lx Ly Lt Cnorm lam : ℝ) : ℝ :=
  let Nr : ℝ := N
  let Br : ℝ := B
  let mr : ℝ := m
  ((1 + lam ^ 2) * (36 * Br ^ 3 * Cnorm ^ 6 * Lt ^ 2 * Ly ^ 2 * Nr ^ 2 * mr
      + 72 * Br ^ 3 * Cnorm ^ 4 * Lt ^ 2 * Lx * Ly * Nr ^ 2 * mr
      + 36 * Br * Lt ^ 2 * Lx ^ 2 * Nr ^ 2
      + 36 * Br ^ 3 * Cnorm ^ 2 * Lt ^ 2 * Lx ^ 2 * Nr ^ 2 * mr
      + 36 * Br * Cnorm ^ 4 * Lt ^ 2 * Ly ^ 2 * Nr ^ 2
      + 18 * Cnorm ^ 2 * Lx * Ly * Nr
      + 72 * Br * Cnorm ^ 2 * Lt ^ 2 * Lx * Ly * Nr ^ 2
      + 9 * Cnorm ^ 4 * Ly ^ 2 * Nr)
    + 3 * Br ^ 2 * Cnorm ^ 6 * Lt ^ 2 * Ly ^ 2 * Nr ^ 2 * mr
    + Cnorm ^ 4 * (72 * Br ^ 3 * Lt ^ 2 * Ly * Nr ^ 2 * mr
      + 6 * Br ^ 2 * Lt ^ 2 * Lx * Ly * Nr ^ 2 * mr
      + 6 * Br ^ 2 * Lt ^ 2 * Ly * Nr ^ 2 * mr
      + 3 * Lt ^ 2 * Ly ^ 2 * Nr ^ 2
      + 3 * Br ^ 2 * Ly ^ 2 * Nr * mr)
    + Cnorm ^ 2 * (96 * Br ^ 3 * Lt ^ 2 * Nr ^ 2 * mr
      + 72 * Br ^ 3 * Lt ^ 2 * Lx * Nr ^ 2 * mr
      + 72 * Br * Lt ^ 2 * Ly * Nr ^ 2
      + 60 * Br ^ 3 * Lt ^ 2 * Nr ^ 2 * lam ^ 2 * mr
      + 18 * Ly * Nr
      + 8 * Br ^ 2 * Lt ^ 2 * Nr ^ 2 * mr
      + 6 * Br ^ 2 * Lt ^ 2 * Lx * Nr ^ 2 * mr
      + 6 * Lt ^ 2 * Lx * Ly * Nr ^ 2
      + 6 * Lt ^ 2 * Ly * Nr ^ 2
      + 3 * Br ^ 2 * Lt ^ 2 * Lx ^ 2 * Nr ^ 2 * mr)
    + 3 * Lt ^ 2 * Lx ^ 2 * Nr ^ 2
    + 96 * Br * Lt ^ 2 * Nr ^ 2
    + 6 * Lt ^ 2 * Lx * Nr ^ 2
    + 8 * Lt ^ 2 * Nr ^ 2
    + 60 * Br * Lt ^ 2 * Nr ^ 2 * lam ^ 2
    + 72 * Br * Lt ^ 2 * Lx * Nr ^ 2
    + 12 * Lx ^ 2 * Nr
    + 9 * Lx ^ 2 * Nr * lam ^ 2
    + 18 * Lx * Nr
    + 15 * Nr * lam ^ 2
    + 24 * Nr
    + 2) / 2

theorem FConst_def (N B m : ℕ) (Lx Ly Lt Cnorm lam : ℝ) :
    FConst N B m Lx Ly Lt Cnorm lam =
      ((1 + lam ^ 2) * (36 * (B : ℝ) ^ 3 * Cnorm ^ 6 * Lt ^ 2 * Ly ^ 2 * (N : ℝ) ^ 2 * (m : ℝ)
          + 72 * (B : ℝ) ^ 3 * Cnorm ^ 4 * Lt ^ 2 * Lx * Ly * (N : ℝ) ^ 2 * (m : ℝ)
          + 36 * (B : ℝ) * Lt ^ 2 * Lx ^ 2 * (N : ℝ) ^ 2
          + 36 * (B : ℝ) ^ 3 * Cnorm ^ 2 * Lt ^ 2 * Lx ^ 2 * (N : ℝ) ^ 2 * (m : ℝ)
          + 36 * (B : ℝ) * Cnorm ^ 4 * Lt ^ 2 * Ly ^ 2 * (N : ℝ) ^ 2
          + 18 * Cnorm ^ 2 * Lx * Ly * (N : ℝ)
          + 72 * (B : ℝ) * Cnorm ^ 2 * Lt ^ 2 * Lx * Ly * (N : ℝ) ^ 2
          + 9 * Cnorm ^ 4 * Ly ^ 2 * (N : ℝ))
        + 3 * (B : ℝ) ^ 2 * Cnorm ^ 6 * Lt ^ 2 * Ly ^ 2 * (N : ℝ) ^ 2 * (m : ℝ)
        + Cnorm ^ 4 * (72 * (B : ℝ) ^ 3 * Lt ^ 2 * Ly * (N : ℝ) ^ 2 * (m : ℝ)
          + 6 * (B : ℝ) ^ 2 * Lt ^ 2 * Lx * Ly * (N : ℝ) ^ 2 * (m : ℝ)
          + 6 * (B : ℝ) ^ 2 * Lt ^ 2 * Ly * (N : ℝ) ^ 2 * (m : ℝ)
          + 3 * Lt ^ 2 * Ly ^ 2 * (N : ℝ) ^ 2
          + 3 * (B : ℝ) ^ 2 * Ly ^ 2 * (N : ℝ) * (m : ℝ))
        + Cnorm ^ 2 * (96 * (B : ℝ) ^ 3 * Lt ^ 2 * (N : ℝ) ^ 2 * (m : ℝ)
          + 72 * (B : ℝ) ^ 3 * Lt ^ 2 * Lx * (N : ℝ) ^ 2 * (m : ℝ)
          + 72 * (B : ℝ) * Lt ^ 2 * Ly * (N : ℝ) ^ 2
          + 60 * (B : ℝ) ^ 3 * Lt ^ 2 * (N : ℝ) ^ 2 * lam ^ 2 * (m : ℝ)
          + 18 * Ly * (N : ℝ)
          + 8 * (B : ℝ) ^ 2 * Lt ^ 2 * (N : ℝ) ^ 2 * (m : ℝ)
          + 6 * (B : ℝ) ^ 2 * Lt ^ 2 * Lx * (N : ℝ) ^ 2 * (m : ℝ)
          + 6 * Lt ^ 2 * Lx * Ly * (N : ℝ) ^ 2
          + 6 * Lt ^ 2 * Ly * (N : ℝ) ^ 2
          + 3 * (B : ℝ) ^ 2 * Lt ^ 2 * Lx ^ 2 * (N : ℝ) ^ 2 * (m : ℝ))
        + 3 * Lt ^ 2 * Lx ^ 2 * (N : ℝ) ^ 2
        + 96 * (B : ℝ) * Lt ^ 2 * (N : ℝ) ^ 2
        + 6 * Lt ^ 2 * Lx * (N : ℝ) ^ 2
        + 8 * Lt ^ 2 * (N : ℝ) ^ 2
        + 60 * (B : ℝ) * Lt ^ 2 * (N : ℝ) ^ 2 * lam ^ 2
        + 72 * (B : ℝ) * Lt ^ 2 * Lx * (N : ℝ) ^ 2
        + 12 * Lx ^ 2 * (N : ℝ)
        + 9 * Lx ^ 2 * (N : ℝ) * lam ^ 2
        + 18 * Lx * (N : ℝ)
        + 15 * (N : ℝ) * lam ^ 2
        + 24 * (N : ℝ)
        + 2) / 2 := by rfl

/-- Polynomial constant $G_\ell$ from `\eqref{eq:bigone_g}`. -/
noncomputable def GConst (N B m : ℕ) (Lx Ly Lt Cnorm lam : ℝ) : ℝ :=
  let Nr : ℝ := N
  let Br : ℝ := B
  let mr : ℝ := m
  (Nr / 2) *
    ((1 + lam ^ 2) * (72 * Br ^ 3 * Cnorm ^ 4 * Lt ^ 2 * Lx * Ly * Nr * mr
        + 72 * Br * Cnorm ^ 2 * Lt ^ 2 * Lx * Ly * Nr
        + 36 * Br ^ 3 * Cnorm ^ 6 * Lt ^ 2 * Ly ^ 2 * Nr * mr
        + 36 * Br ^ 3 * Cnorm ^ 2 * Lt ^ 2 * Lx ^ 2 * Nr * mr
        + 36 * Br * Cnorm ^ 4 * Lt ^ 2 * Ly ^ 2 * Nr
        + 36 * Br * Lt ^ 2 * Lx ^ 2 * Nr)
      + 3 * Br ^ 2 * Cnorm ^ 6 * Lt ^ 2 * Ly ^ 2 * Nr * mr
      + Cnorm ^ 4 * (72 * Br ^ 3 * Lt ^ 2 * Ly * Nr * mr
        + 6 * Br ^ 2 * Lt ^ 2 * Lx * Ly * Nr * mr
        + 6 * Br ^ 2 * Lt ^ 2 * Ly * Nr * mr
        + 3 * Br ^ 2 * Ly ^ 2 * mr
        + 3 * Lt ^ 2 * Ly ^ 2 * Nr)
      + Cnorm ^ 2 * (96 * Br ^ 3 * Lt ^ 2 * Nr * mr
        + 72 * Br ^ 3 * Lt ^ 2 * Lx * Nr * mr
        + 72 * Br * Lt ^ 2 * Ly * Nr
        + 60 * Br ^ 3 * Lt ^ 2 * Nr * lam ^ 2 * mr
        + 8 * Br ^ 2 * Lt ^ 2 * Nr * mr
        + 6 * Br ^ 2 * Lt ^ 2 * Lx * Nr * mr
        + 6 * Lt ^ 2 * Lx * Ly * Nr
        + 6 * Lt ^ 2 * Ly * Nr
        + 3 * Br ^ 2 * Lt ^ 2 * Lx ^ 2 * Nr * mr
        + Br * Ly * Nr)
      + 96 * Br * Lt ^ 2 * Nr
      + 72 * Br * Lt ^ 2 * Lx * Nr
      + 60 * Br * Lt ^ 2 * Nr * lam ^ 2
      + 8 * Lt ^ 2 * Nr
      + 6 * Lt ^ 2 * Lx * Nr
      + 3 * Lx ^ 2
      + 3 * Lt ^ 2 * Lx ^ 2 * Nr
      + Br * Lx)

theorem GConst_def (N B m : ℕ) (Lx Ly Lt Cnorm lam : ℝ) :
    GConst N B m Lx Ly Lt Cnorm lam =
      ((N : ℝ) / 2) *
        ((1 + lam ^ 2) * (72 * (B : ℝ) ^ 3 * Cnorm ^ 4 * Lt ^ 2 * Lx * Ly * (N : ℝ) * (m : ℝ)
            + 72 * (B : ℝ) * Cnorm ^ 2 * Lt ^ 2 * Lx * Ly * (N : ℝ)
            + 36 * (B : ℝ) ^ 3 * Cnorm ^ 6 * Lt ^ 2 * Ly ^ 2 * (N : ℝ) * (m : ℝ)
            + 36 * (B : ℝ) ^ 3 * Cnorm ^ 2 * Lt ^ 2 * Lx ^ 2 * (N : ℝ) * (m : ℝ)
            + 36 * (B : ℝ) * Cnorm ^ 4 * Lt ^ 2 * Ly ^ 2 * (N : ℝ)
            + 36 * (B : ℝ) * Lt ^ 2 * Lx ^ 2 * (N : ℝ))
          + 3 * (B : ℝ) ^ 2 * Cnorm ^ 6 * Lt ^ 2 * Ly ^ 2 * (N : ℝ) * (m : ℝ)
          + Cnorm ^ 4 * (72 * (B : ℝ) ^ 3 * Lt ^ 2 * Ly * (N : ℝ) * (m : ℝ)
            + 6 * (B : ℝ) ^ 2 * Lt ^ 2 * Lx * Ly * (N : ℝ) * (m : ℝ)
            + 6 * (B : ℝ) ^ 2 * Lt ^ 2 * Ly * (N : ℝ) * (m : ℝ)
            + 3 * (B : ℝ) ^ 2 * Ly ^ 2 * (m : ℝ)
            + 3 * Lt ^ 2 * Ly ^ 2 * (N : ℝ))
          + Cnorm ^ 2 * (96 * (B : ℝ) ^ 3 * Lt ^ 2 * (N : ℝ) * (m : ℝ)
            + 72 * (B : ℝ) ^ 3 * Lt ^ 2 * Lx * (N : ℝ) * (m : ℝ)
            + 72 * (B : ℝ) * Lt ^ 2 * Ly * (N : ℝ)
            + 60 * (B : ℝ) ^ 3 * Lt ^ 2 * (N : ℝ) * lam ^ 2 * (m : ℝ)
            + 8 * (B : ℝ) ^ 2 * Lt ^ 2 * (N : ℝ) * (m : ℝ)
            + 6 * (B : ℝ) ^ 2 * Lt ^ 2 * Lx * (N : ℝ) * (m : ℝ)
            + 6 * Lt ^ 2 * Lx * Ly * (N : ℝ)
            + 6 * Lt ^ 2 * Ly * (N : ℝ)
            + 3 * (B : ℝ) ^ 2 * Lt ^ 2 * Lx ^ 2 * (N : ℝ) * (m : ℝ)
            + (B : ℝ) * Ly * (N : ℝ))
          + 96 * (B : ℝ) * Lt ^ 2 * (N : ℝ)
          + 72 * (B : ℝ) * Lt ^ 2 * Lx * (N : ℝ)
          + 60 * (B : ℝ) * Lt ^ 2 * (N : ℝ) * lam ^ 2
          + 8 * Lt ^ 2 * (N : ℝ)
          + 6 * Lt ^ 2 * Lx * (N : ℝ)
          + 3 * Lx ^ 2
          + 3 * Lt ^ 2 * Lx ^ 2 * (N : ℝ)
          + (B : ℝ) * Lx) := by rfl

/-- Rate constant $c_\ell = D_\ell / (2 F_\ell + 2 D_\ell)$ (`\eqref{eq:bigone_candrhoandbandd}`).
-/
noncomputable def cConst (D F : ℝ) : ℝ :=
  D / (2 * F + 2 * D)

theorem cConst_def (D F : ℝ) : cConst D F = D / (2 * F + 2 * D) := by rfl

/-- Contraction factor $\rho_\ell = 1 - \gamma_\ell c_\ell$ (`\eqref{eq:bigone_candrhoandbandd}`).
-/
def rhoConst (γ c : ℝ) : ℝ :=
  1 - γ * c

theorem rhoConst_def (γ c : ℝ) : rhoConst γ c = 1 - γ * c := by rfl

/-- Initial cost bound $a_0$ from Theorem 1 (`5-Convergence.tex:83-84`). -/
noncomputable def aZero (B : ℕ) (LJ0 Cnorm diamX D0 E0 F0 G0 : ℝ) : ℝ :=
  max (LJ0 * (1 + Cnorm) * diamX)
    (8 * E0 * (G0 / F0 + E0 / D0) * F0 / D0 * (B : ℝ) * diamX ^ 2)

theorem aZero_def (B : ℕ) (LJ0 Cnorm diamX D0 E0 F0 G0 : ℝ) :
    aZero B LJ0 Cnorm diamX D0 E0 F0 G0 =
      max (LJ0 * (1 + Cnorm) * diamX)
        (8 * E0 * (G0 / F0 + E0 / D0) * F0 / D0 * (B : ℝ) * diamX ^ 2) := by rfl

/-- Initial input-step bound $b_0$ from Theorem 1 (`5-Convergence.tex:87`). -/
noncomputable def bZero (D0 E0 F0 G0 a0 : ℝ) : ℝ :=
  D0 / (8 * E0 * (G0 / F0 + E0 / D0) * F0) * a0

theorem bZero_def (D0 E0 F0 G0 a0 : ℝ) :
    bZero D0 E0 F0 G0 a0 = D0 / (8 * E0 * (G0 / F0 + E0 / D0) * F0) * a0 := by rfl

/-- Input-step bound $b_\ell = B \mathrm{diam}(\mathcal{X})^2$ for Theorem 2
(`\eqref{eq:bigone_candrhoandbandd}`). -/
def bConst (B : ℕ) (diamX : ℝ) : ℝ :=
  (B : ℝ) * diamX ^ 2

theorem bConst_def (B : ℕ) (diamX : ℝ) : bConst B diamX = (B : ℝ) * diamX ^ 2 := by rfl

/-- Output-step bound $d_\ell = B^2 m \lVert C\rVert^2 b_\ell$
(`\eqref{eq:bigone_candrhoandbandd}`). -/
def dConst (B m : ℕ) (Cnorm b : ℝ) : ℝ :=
  (B : ℝ) ^ 2 * (m : ℝ) * Cnorm ^ 2 * b

theorem dConst_def (B m : ℕ) (Cnorm b : ℝ) :
    dConst B m Cnorm b = (B : ℝ) ^ 2 * (m : ℝ) * Cnorm ^ 2 * b := by rfl

/-- Epoch variation increment $V_\ell$ from Theorem 3 (`5-Convergence.tex:301-302`) and
Appendix C (`Lemmas/Thm2.tex:443-447, 923-927`). -/
noncomputable def VConst (B : ℕ) (Δ LtTime LJ σ Cnorm Mx My diamX Lx Ly D E F G : ℝ) : ℝ :=
  2 * Δ * LtTime + LJ * σ * (1 + Cnorm) + (Mx + My * Cnorm) * (B : ℝ) * diamX +
    8 * E * (G / F + E / D) * F * (B : ℝ) ^ 2 * diamX ^ 2 * (Lx + Ly * Cnorm ^ 2) / (2 * D)

theorem VConst_def (B : ℕ) (Δ LtTime LJ σ Cnorm Mx My diamX Lx Ly D E F G : ℝ) :
    VConst B Δ LtTime LJ σ Cnorm Mx My diamX Lx Ly D E F G =
      2 * Δ * LtTime + LJ * σ * (1 + Cnorm) + (Mx + My * Cnorm) * (B : ℝ) * diamX +
        8 * E * (G / F + E / D) * F * (B : ℝ) ^ 2 * diamX ^ 2 *
          (Lx + Ly * Cnorm ^ 2) / (2 * D) := by rfl

/-- Stepsize upper threshold $\gamma_{\max,\ell}$ as the 8-term minimum of
`\eqref{eq:bigone_gmax}` (`5-Convergence.tex:172-178`). -/
noncomputable def gammaMax (N B : ℕ) (Lx Ly Cnorm D E F G c a b : ℝ) : ℝ :=
  let Nr : ℝ := N
  let Br : ℝ := B
  let Bcoef : ℝ := a / b + 2 * E + D * c
  min (2 / ((3 * Nr + 1) * Br * Lx + (3 * Nr ^ 2 + 1) * Br * Cnorm ^ 2 * Ly))
    (min (2 / ((1 + Br) * Lx + (1 + Br * Nr) * Cnorm ^ 2 * Ly))
      (min (D / E)
        (min ((G / F + E / D)⁻¹)
          (min (1 / (2 * c))
            (min (D / (8 * F * (G / F + E / D) * c))
              (min ((Bcoef - Real.sqrt (Bcoef ^ 2 - 4 * D * E * c)) / (2 * E * c))
                (1 / 2)))))))

theorem gammaMax_def (N B : ℕ) (Lx Ly Cnorm D E F G c a b : ℝ) :
    gammaMax N B Lx Ly Cnorm D E F G c a b =
      min (2 / ((3 * (N : ℝ) + 1) * (B : ℝ) * Lx +
          (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * Cnorm ^ 2 * Ly))
        (min (2 / ((1 + (B : ℝ)) * Lx + (1 + (B : ℝ) * (N : ℝ)) * Cnorm ^ 2 * Ly))
          (min (D / E)
            (min ((G / F + E / D)⁻¹)
              (min (1 / (2 * c))
                (min (D / (8 * F * (G / F + E / D) * c))
                  (min ((a / b + 2 * E + D * c -
                      Real.sqrt ((a / b + 2 * E + D * c) ^ 2 - 4 * D * E * c)) /
                      (2 * E * c))
                    (1 / 2))))))) := by rfl

end Constants

/-! ### Problem-Specialized Epoch Constants -/

namespace FeedbackProblem

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ}

/-- Problem-specialized $D_\ell$ for stepsize $\gamma_\ell$. -/
noncomputable def DAt (P : FeedbackProblem N nBlock mBlock) (B : ℕ) (γ : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  DConst N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖ (γ ℓ)

theorem DAt_def (P : FeedbackProblem N nBlock mBlock) (B : ℕ) (γ : ℕ → ℝ) (ℓ : ℕ) :
    P.DAt B γ ℓ = DConst N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖ (γ ℓ) := by rfl

/-- Problem-specialized $E_\ell$. -/
noncomputable def EAt (P : FeedbackProblem N nBlock mBlock) (B ℓ : ℕ) : ℝ :=
  EConst N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖

theorem EAt_def (P : FeedbackProblem N nBlock mBlock) (B ℓ : ℕ) :
    P.EAt B ℓ = EConst N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖ := by rfl

/-- Problem-specialized $F_\ell$. -/
noncomputable def FAt (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B ℓ : ℕ) : ℝ :=
  FConst N B (totalOutputDim mBlock) (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ (P.errBoundLam p ℓ)

theorem FAt_def (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B ℓ : ℕ) :
    P.FAt p B ℓ =
      FConst N B (totalOutputDim mBlock) (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖
        (P.errBoundLam p ℓ) := by rfl

/-- Problem-specialized $G_\ell$. -/
noncomputable def GAt (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B ℓ : ℕ) : ℝ :=
  GConst N B (totalOutputDim mBlock) (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖ (P.errBoundLam p ℓ)

theorem GAt_def (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B ℓ : ℕ) :
    P.GAt p B ℓ =
      GConst N B (totalOutputDim mBlock) (P.Lx ℓ) (P.Ly ℓ) (P.Lt ℓ) ‖P.C‖
        (P.errBoundLam p ℓ) := by rfl

/-- Problem-specialized $c_\ell = D_\ell / (2 F_\ell + 2 D_\ell)$. -/
noncomputable def cAt (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B : ℕ) (γ : ℕ → ℝ)
    (ℓ : ℕ) : ℝ :=
  cConst (P.DAt B γ ℓ) (P.FAt p B ℓ)

theorem cAt_def (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B : ℕ) (γ : ℕ → ℝ) (ℓ : ℕ) :
    P.cAt p B γ ℓ = cConst (P.DAt B γ ℓ) (P.FAt p B ℓ) := by rfl

/-- Problem-specialized $\rho_\ell = 1 - \gamma_\ell c_\ell$. -/
noncomputable def rhoAt (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B : ℕ) (γ : ℕ → ℝ)
    (ℓ : ℕ) : ℝ :=
  rhoConst (γ ℓ) (P.cAt p B γ ℓ)

theorem rhoAt_def (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B : ℕ) (γ : ℕ → ℝ) (ℓ : ℕ) :
    P.rhoAt p B γ ℓ = rhoConst (γ ℓ) (P.cAt p B γ ℓ) := by rfl

/-- Problem-specialized $a_0$ for Theorem 1 (`5-Convergence.tex:83-84`). -/
noncomputable def aZeroAt (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B : ℕ)
    (γ : ℕ → ℝ) : ℝ :=
  aZero B (P.LJ 0) ‖P.C‖ (Metric.diam P.xSet)
    (P.DAt B γ 0) (P.EAt B 0) (P.FAt p B 0) (P.GAt p B 0)

theorem aZeroAt_def (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B : ℕ) (γ : ℕ → ℝ) :
    P.aZeroAt p B γ =
      aZero B (P.LJ 0) ‖P.C‖ (Metric.diam P.xSet)
        (P.DAt B γ 0) (P.EAt B 0) (P.FAt p B 0) (P.GAt p B 0) := by rfl

/-- Problem-specialized $b_0$ for Theorem 1 (`5-Convergence.tex:87`). -/
noncomputable def bZeroAt (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B : ℕ)
    (γ : ℕ → ℝ) : ℝ :=
  bZero (P.DAt B γ 0) (P.EAt B 0) (P.FAt p B 0) (P.GAt p B 0) (P.aZeroAt p B γ)

theorem bZeroAt_def (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B : ℕ) (γ : ℕ → ℝ) :
    P.bZeroAt p B γ =
      bZero (P.DAt B γ 0) (P.EAt B 0) (P.FAt p B 0) (P.GAt p B 0) (P.aZeroAt p B γ) := by rfl

/-- Problem-specialized $d_0 = B^2 m \lVert C\rVert^2 b_0$ for Theorem 1. -/
noncomputable def dZeroAt (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B : ℕ)
    (γ : ℕ → ℝ) : ℝ :=
  dConst B (totalOutputDim mBlock) ‖P.C‖ (P.bZeroAt p B γ)

theorem dZeroAt_def (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B : ℕ) (γ : ℕ → ℝ) :
    P.dZeroAt p B γ = dConst B (totalOutputDim mBlock) ‖P.C‖ (P.bZeroAt p B γ) := by rfl

/-- Problem-specialized $b_\ell = B \mathrm{diam}(\mathcal{X})^2$ for Theorem 2. -/
noncomputable def bAt (P : FeedbackProblem N nBlock mBlock) (B : ℕ) : ℝ :=
  bConst B (Metric.diam P.xSet)

theorem bAt_def (P : FeedbackProblem N nBlock mBlock) (B : ℕ) :
    P.bAt B = bConst B (Metric.diam P.xSet) := by rfl

/-- Problem-specialized $d_\ell = B^2 m \lVert C\rVert^2 b_\ell$ for Theorem 2. -/
noncomputable def dAt (P : FeedbackProblem N nBlock mBlock) (B : ℕ) : ℝ :=
  dConst B (totalOutputDim mBlock) ‖P.C‖ (P.bAt B)

theorem dAt_def (P : FeedbackProblem N nBlock mBlock) (B : ℕ) :
    P.dAt B = dConst B (totalOutputDim mBlock) ‖P.C‖ (P.bAt B) := by rfl

/-- Problem-specialized $V_\ell$ for Theorems 2--4 (`5-Convergence.tex:301-302`). -/
noncomputable def VAt (P : FeedbackProblem N nBlock mBlock) (p LtTime Δ : ℝ) (σ : ℕ → ℝ)
    (B : ℕ) (γ : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  VConst B Δ LtTime (P.LJ ℓ) (σ ℓ) ‖P.C‖ (P.Mx ℓ) (P.My ℓ) (Metric.diam P.xSet)
    (P.Lx ℓ) (P.Ly ℓ) (P.DAt B γ ℓ) (P.EAt B ℓ) (P.FAt p B ℓ) (P.GAt p B ℓ)

theorem VAt_def (P : FeedbackProblem N nBlock mBlock) (p LtTime Δ : ℝ) (σ : ℕ → ℝ)
    (B : ℕ) (γ : ℕ → ℝ) (ℓ : ℕ) :
    P.VAt p LtTime Δ σ B γ ℓ =
      VConst B Δ LtTime (P.LJ ℓ) (σ ℓ) ‖P.C‖ (P.Mx ℓ) (P.My ℓ) (Metric.diam P.xSet)
        (P.Lx ℓ) (P.Ly ℓ) (P.DAt B γ ℓ) (P.EAt B ℓ) (P.FAt p B ℓ) (P.GAt p B ℓ) := by rfl

/-- Recursive tracking bound $a_\ell$ (`a_0` at $\ell = 0$, and
$a_{\ell + 1} = a_\ell \rho_\ell^{r_\ell - 1} + V_{\ell + 1}$ for $\ell \ge 0$). -/
noncomputable def aSeq (P : FeedbackProblem N nBlock mBlock) (p LtTime Δ : ℝ) (σ : ℕ → ℝ)
    (r : ℕ → ℕ) (B : ℕ) (γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => P.aZeroAt p B γ
  | ℓ + 1 =>
      P.aSeq p LtTime Δ σ r B γ ℓ * P.rhoAt p B γ ℓ ^ ((r ℓ : ℤ) - 1) +
        P.VAt p LtTime Δ σ B γ (ℓ + 1)

@[simp]
theorem aSeq_zero (P : FeedbackProblem N nBlock mBlock) (p LtTime Δ : ℝ) (σ : ℕ → ℝ)
    (r : ℕ → ℕ) (B : ℕ) (γ : ℕ → ℝ) :
    P.aSeq p LtTime Δ σ r B γ 0 = P.aZeroAt p B γ := by rfl

@[simp]
theorem aSeq_succ (P : FeedbackProblem N nBlock mBlock) (p LtTime Δ : ℝ) (σ : ℕ → ℝ)
    (r : ℕ → ℕ) (B : ℕ) (γ : ℕ → ℝ) (ℓ : ℕ) :
    P.aSeq p LtTime Δ σ r B γ (ℓ + 1) =
      P.aSeq p LtTime Δ σ r B γ ℓ * P.rhoAt p B γ ℓ ^ ((r ℓ : ℤ) - 1) +
        P.VAt p LtTime Δ σ B γ (ℓ + 1) := by rfl

/-- Stepsize threshold $\gamma_{\max,0}$ for Theorem 1 (using $a_0$ and $b_0$). -/
noncomputable def gammaMaxZero (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B : ℕ)
    (γ : ℕ → ℝ) : ℝ :=
  gammaMax N B (P.Lx 0) (P.Ly 0) ‖P.C‖
    (P.DAt B γ 0) (P.EAt B 0) (P.FAt p B 0) (P.GAt p B 0) (P.cAt p B γ 0)
    (P.aZeroAt p B γ) (P.bZeroAt p B γ)

theorem gammaMaxZero_def (P : FeedbackProblem N nBlock mBlock) (p : ℝ) (B : ℕ) (γ : ℕ → ℝ) :
    P.gammaMaxZero p B γ =
      gammaMax N B (P.Lx 0) (P.Ly 0) ‖P.C‖
        (P.DAt B γ 0) (P.EAt B 0) (P.FAt p B 0) (P.GAt p B 0) (P.cAt p B γ 0)
        (P.aZeroAt p B γ) (P.bZeroAt p B γ) := by rfl

/-- Stepsize threshold $\gamma_{\max,\ell}$ for Theorem 2 (`\eqref{eq:bigone_gmax}`): uses
$(a_0, b_0)$ at $\ell = 0$ and $(a_\ell, b_\ell)$ for $\ell \ge 1$. -/
noncomputable def gammaMaxAt (P : FeedbackProblem N nBlock mBlock) (p LtTime Δ : ℝ)
    (σ : ℕ → ℝ) (r : ℕ → ℕ) (B : ℕ) (γ : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then P.gammaMaxZero p B γ
  else gammaMax N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖
    (P.DAt B γ ℓ) (P.EAt B ℓ) (P.FAt p B ℓ) (P.GAt p B ℓ) (P.cAt p B γ ℓ)
    (P.aSeq p LtTime Δ σ r B γ ℓ) (P.bAt B)

theorem gammaMaxAt_def (P : FeedbackProblem N nBlock mBlock) (p LtTime Δ : ℝ)
    (σ : ℕ → ℝ) (r : ℕ → ℕ) (B : ℕ) (γ : ℕ → ℝ) (ℓ : ℕ) :
    P.gammaMaxAt p LtTime Δ σ r B γ ℓ =
      if ℓ = 0 then P.gammaMaxZero p B γ
      else gammaMax N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖
        (P.DAt B γ ℓ) (P.EAt B ℓ) (P.FAt p B ℓ) (P.GAt p B ℓ) (P.cAt p B γ ℓ)
        (P.aSeq p LtTime Δ σ r B γ ℓ) (P.bAt B) := by rfl

@[simp]
theorem gammaMaxAt_zero (P : FeedbackProblem N nBlock mBlock) (p LtTime Δ : ℝ)
    (σ : ℕ → ℝ) (r : ℕ → ℕ) (B : ℕ) (γ : ℕ → ℝ) :
    P.gammaMaxAt p LtTime Δ σ r B γ 0 = P.gammaMaxZero p B γ := by rfl

@[simp]
theorem gammaMaxAt_succ (P : FeedbackProblem N nBlock mBlock) (p LtTime Δ : ℝ)
    (σ : ℕ → ℝ) (r : ℕ → ℕ) (B : ℕ) (γ : ℕ → ℝ) (ℓ : ℕ) :
    P.gammaMaxAt p LtTime Δ σ r B γ (ℓ + 1) =
      gammaMax N B (P.Lx (ℓ + 1)) (P.Ly (ℓ + 1)) ‖P.C‖
        (P.DAt B γ (ℓ + 1)) (P.EAt B (ℓ + 1)) (P.FAt p B (ℓ + 1)) (P.GAt p B (ℓ + 1))
        (P.cAt p B γ (ℓ + 1)) (P.aSeq p LtTime Δ σ r B γ (ℓ + 1)) (P.bAt B) := by rfl

end FeedbackProblem

end Papers.arxiv_2312_00646
