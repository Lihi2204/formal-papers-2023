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

public import Papers.arxiv_2312_00646.ErrorBound
public import Papers.arxiv_2312_00646.AsyncBounds

/-!
# Cost Suboptimality Constants, Polynomial Identities, and Anchor Descent

Auxiliary constants $M_\ell, A_1, \dots, A_6, Z_1, \dots, Z_4, Q_\ell, R_\ell$, exact polynomial
identities $Q_\ell = F_\ell$ and $R_\ell = G_\ell$, and the anchor-to-block-end objective descent
bound (`Lemmas/aSimilarArgument.tex`) for `arXiv:2312.00646v1`.

## Main declarations

- `Papers.arxiv_2312_00646.MConst`, `Papers.arxiv_2312_00646.A1Const`,
  `Papers.arxiv_2312_00646.A2Const`, `Papers.arxiv_2312_00646.A3Const`,
  `Papers.arxiv_2312_00646.A4Const`, `Papers.arxiv_2312_00646.A5Const`,
  `Papers.arxiv_2312_00646.A6Const`: Lemma 10 auxiliary constants.
- `Papers.arxiv_2312_00646.Z1Const`, `Papers.arxiv_2312_00646.Z2Const`,
  `Papers.arxiv_2312_00646.Z3Const`, `Papers.arxiv_2312_00646.Z4Const`,
  `Papers.arxiv_2312_00646.QConst`, `Papers.arxiv_2312_00646.RConst`,
  `Papers.arxiv_2312_00646.QConst_eq_FConst`, `Papers.arxiv_2312_00646.RConst_eq_GConst`:
  Lemma 11 polynomial decomposition matching `FConst` and `GConst`.
- `Papers.arxiv_2312_00646.obj_k_add_B_sub_anchor_le`: block-end objective bound relative to the
  intermediate first-computation anchor $(a, b)$.

## Source correspondence

- `Lemmas/Lemma10.tex`
- `Lemmas/aSimilarArgument.tex` (lines 1--348)
- `Lemmas/Lemma11.tex`
- `5-Convergence.tex` (`\eqref{eq:bigone_f}`, `\eqref{eq:bigone_g}`)
- `arXiv:2312.00646v1`

-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Auxiliary Constants and Polynomial Identities (`Lemmas 10--11`) -/

section Constants

/-- Auxiliary constant $M_\ell = \frac{3}{2}(K + 1/\gamma)^2 + \frac{5}{2}$
(`Lemmas/Lemma10.tex:17`). -/
noncomputable def MConst (K γ : ℝ) : ℝ := (3 / 2) * (K + 1 / γ) ^ 2 + 5 / 2

theorem MConst_def (K γ : ℝ) : MConst K γ = (3 / 2) * (K + 1 / γ) ^ 2 + 5 / 2 := by rfl

/-- Auxiliary constant $A_1 = N^2 M \gamma^2 L_t^2 + \frac{3}{2} N L_x^2$
(`Lemmas/Lemma10.tex:10`). -/
noncomputable def A1Const (N : ℕ) (Lx Lt M γ : ℝ) : ℝ :=
  (N : ℝ) ^ 2 * M * γ ^ 2 * Lt ^ 2 + (3 / 2) * (N : ℝ) * Lx ^ 2

theorem A1Const_def (N : ℕ) (Lx Lt M γ : ℝ) :
    A1Const N Lx Lt M γ = (N : ℝ) ^ 2 * M * γ ^ 2 * Lt ^ 2 + (3 / 2) * (N : ℝ) * Lx ^ 2 := by rfl

/-- Auxiliary constant $A_2 = N^2 M \gamma^2 L_t^2 + \frac{3}{2} N L_y^2 \lVert C\rVert^2$
(`Lemmas/Lemma10.tex:11`). -/
noncomputable def A2Const (N : ℕ) (Ly Lt Cnorm M γ : ℝ) : ℝ :=
  (N : ℝ) ^ 2 * M * γ ^ 2 * Lt ^ 2 + (3 / 2) * (N : ℝ) * Ly ^ 2 * Cnorm ^ 2

theorem A2Const_def (N : ℕ) (Ly Lt Cnorm M γ : ℝ) :
    A2Const N Ly Lt Cnorm M γ =
      (N : ℝ) ^ 2 * M * γ ^ 2 * Lt ^ 2 + (3 / 2) * (N : ℝ) * Ly ^ 2 * Cnorm ^ 2 := by rfl

/-- Auxiliary constant $A_3$ (`Lemmas/Lemma10.tex:14`). -/
noncomputable def A3Const (N B : ℕ) (K Lt lam M γ : ℝ) : ℝ :=
  (N : ℝ) * M + (N : ℝ) * ((3 / 2) * K ^ 2 + 5 / 2) * (lam ^ 2 / γ ^ 2) *
    ((1 + 2 * γ * (1 + γ) * Lt ^ 2 * (B : ℝ) * (N : ℝ)) / (1 - γ))

theorem A3Const_def (N B : ℕ) (K Lt lam M γ : ℝ) :
    A3Const N B K Lt lam M γ =
      (N : ℝ) * M + (N : ℝ) * ((3 / 2) * K ^ 2 + 5 / 2) * (lam ^ 2 / γ ^ 2) *
        ((1 + 2 * γ * (1 + γ) * Lt ^ 2 * (B : ℝ) * (N : ℝ)) / (1 - γ)) := by rfl

/-- Auxiliary constant $A_4$ (`Lemmas/Lemma10.tex:15`). -/
noncomputable def A4Const (N B : ℕ) (K Lt lam M γ : ℝ) : ℝ :=
  (N : ℝ) * M + (N : ℝ) * ((3 / 2) * K ^ 2 + 5 / 2) * (lam ^ 2 / γ ^ 2) *
    ((2 * γ * (1 + γ) * Lt ^ 2 * (B : ℝ) * (N : ℝ)) / (1 - γ))

theorem A4Const_def (N B : ℕ) (K Lt lam M γ : ℝ) :
    A4Const N B K Lt lam M γ =
      (N : ℝ) * M + (N : ℝ) * ((3 / 2) * K ^ 2 + 5 / 2) * (lam ^ 2 / γ ^ 2) *
        ((2 * γ * (1 + γ) * Lt ^ 2 * (B : ℝ) * (N : ℝ)) / (1 - γ)) := by rfl

/-- Auxiliary constant $A_5 = N B (L_x + L_y N \lVert C\rVert^2) / 2$
(`Lemmas/Lemma10.tex:16`). -/
noncomputable def A5Const (N B : ℕ) (Lx Ly Cnorm : ℝ) : ℝ :=
  (N : ℝ) * (B : ℝ) * (Lx + Ly * (N : ℝ) * Cnorm ^ 2) / 2

theorem A5Const_def (N B : ℕ) (Lx Ly Cnorm : ℝ) :
    A5Const N B Lx Ly Cnorm = (N : ℝ) * (B : ℝ) * (Lx + Ly * (N : ℝ) * Cnorm ^ 2) / 2 := by rfl

/-- Auxiliary constant $A_6 = B^2 m \lVert C\rVert^2$ (`Lemmas/Lemma10.tex:159`). -/
def A6Const (B m : ℕ) (Cnorm : ℝ) : ℝ := (B : ℝ) ^ 2 * (m : ℝ) * Cnorm ^ 2

theorem A6Const_def (B m : ℕ) (Cnorm : ℝ) :
    A6Const B m Cnorm = (B : ℝ) ^ 2 * (m : ℝ) * Cnorm ^ 2 := by rfl

/-- Auxiliary polynomial $Z_1$ (`Lemmas/Lemma11.tex:15-16`). -/
noncomputable def Z1Const (N : ℕ) (Lx Ly Lt Cnorm : ℝ) : ℝ :=
  ((N : ℝ) / 2) * (3 * Cnorm ^ 4 * Lt ^ 2 * Ly ^ 2 * (N : ℝ) +
    6 * Cnorm ^ 2 * Lt ^ 2 * Lx * Ly * (N : ℝ) + 3 * Lt ^ 2 * Lx ^ 2 * (N : ℝ) +
    6 * Cnorm ^ 2 * Lt ^ 2 * Ly * (N : ℝ) + 6 * Lt ^ 2 * Lx * (N : ℝ) +
    8 * Lt ^ 2 * (N : ℝ) + 3 * Lx ^ 2)

theorem Z1Const_def (N : ℕ) (Lx Ly Lt Cnorm : ℝ) :
    Z1Const N Lx Ly Lt Cnorm =
      ((N : ℝ) / 2) * (3 * Cnorm ^ 4 * Lt ^ 2 * Ly ^ 2 * (N : ℝ) +
        6 * Cnorm ^ 2 * Lt ^ 2 * Lx * Ly * (N : ℝ) + 3 * Lt ^ 2 * Lx ^ 2 * (N : ℝ) +
        6 * Cnorm ^ 2 * Lt ^ 2 * Ly * (N : ℝ) + 6 * Lt ^ 2 * Lx * (N : ℝ) +
        8 * Lt ^ 2 * (N : ℝ) + 3 * Lx ^ 2) := by rfl

/-- Auxiliary polynomial $Z_2$ (`Lemmas/Lemma11.tex:19-20`). -/
noncomputable def Z2Const (N : ℕ) (Lx Ly Lt Cnorm : ℝ) : ℝ :=
  ((N : ℝ) / 2) * (3 * Cnorm ^ 4 * Lt ^ 2 * Ly ^ 2 * (N : ℝ) +
    6 * Cnorm ^ 2 * Lt ^ 2 * Lx * Ly * (N : ℝ) + 3 * Cnorm ^ 2 * Ly ^ 2 +
    6 * Cnorm ^ 2 * Lt ^ 2 * Ly * (N : ℝ) + 3 * Lt ^ 2 * Lx ^ 2 * (N : ℝ) +
    6 * Lt ^ 2 * Lx * (N : ℝ) + 8 * Lt ^ 2 * (N : ℝ))

theorem Z2Const_def (N : ℕ) (Lx Ly Lt Cnorm : ℝ) :
    Z2Const N Lx Ly Lt Cnorm =
      ((N : ℝ) / 2) * (3 * Cnorm ^ 4 * Lt ^ 2 * Ly ^ 2 * (N : ℝ) +
        6 * Cnorm ^ 2 * Lt ^ 2 * Lx * Ly * (N : ℝ) + 3 * Cnorm ^ 2 * Ly ^ 2 +
        6 * Cnorm ^ 2 * Lt ^ 2 * Ly * (N : ℝ) + 3 * Lt ^ 2 * Lx ^ 2 * (N : ℝ) +
        6 * Lt ^ 2 * Lx * (N : ℝ) + 8 * Lt ^ 2 * (N : ℝ)) := by rfl

/-- Auxiliary polynomial $Z_3$ (`Lemmas/Lemma11.tex:23-35`). -/
noncomputable def Z3Const (N B : ℕ) (Lx Ly Lt Cnorm lam : ℝ) : ℝ :=
  ((N : ℝ) / 2) * ((1 + lam ^ 2) * (36 * (B : ℝ) * Cnorm ^ 4 * Lt ^ 2 * Ly ^ 2 * (N : ℝ) +
    9 * Cnorm ^ 4 * Ly ^ 2 + 72 * (B : ℝ) * Cnorm ^ 2 * Lt ^ 2 * Lx * Ly * (N : ℝ) +
    18 * Cnorm ^ 2 * Lx * Ly + 36 * (B : ℝ) * Lt ^ 2 * Lx ^ 2 * (N : ℝ) + 9 * Lx ^ 2) +
    72 * (B : ℝ) * Cnorm ^ 2 * Lt ^ 2 * Ly * (N : ℝ) + 72 * (B : ℝ) * Lt ^ 2 * Lx * (N : ℝ) +
    60 * (B : ℝ) * Lt ^ 2 * (N : ℝ) * lam ^ 2 + 96 * (B : ℝ) * Lt ^ 2 * (N : ℝ) +
    18 * Ly * Cnorm ^ 2 + 18 * Lx + 15 * lam ^ 2 + 24)

theorem Z3Const_def (N B : ℕ) (Lx Ly Lt Cnorm lam : ℝ) :
    Z3Const N B Lx Ly Lt Cnorm lam =
      ((N : ℝ) / 2) * ((1 + lam ^ 2) * (36 * (B : ℝ) * Cnorm ^ 4 * Lt ^ 2 * Ly ^ 2 * (N : ℝ) +
        9 * Cnorm ^ 4 * Ly ^ 2 + 72 * (B : ℝ) * Cnorm ^ 2 * Lt ^ 2 * Lx * Ly * (N : ℝ) +
        18 * Cnorm ^ 2 * Lx * Ly + 36 * (B : ℝ) * Lt ^ 2 * Lx ^ 2 * (N : ℝ) + 9 * Lx ^ 2) +
        72 * (B : ℝ) * Cnorm ^ 2 * Lt ^ 2 * Ly * (N : ℝ) + 72 * (B : ℝ) * Lt ^ 2 * Lx * (N : ℝ) +
        60 * (B : ℝ) * Lt ^ 2 * (N : ℝ) * lam ^ 2 + 96 * (B : ℝ) * Lt ^ 2 * (N : ℝ) +
        18 * Ly * Cnorm ^ 2 + 18 * Lx + 15 * lam ^ 2 + 24) := by rfl

/-- Auxiliary polynomial $Z_4$ (`Lemmas/Lemma11.tex:38-47`). -/
noncomputable def Z4Const (N B : ℕ) (Lx Ly Lt Cnorm lam : ℝ) : ℝ :=
  (N : ℝ) ^ 2 * Lt ^ 2 * (B : ℝ) * ((1 + lam ^ 2) * (18 * Cnorm ^ 4 * Ly ^ 2 +
    36 * Cnorm ^ 2 * Lx * Ly + 18 * Lx ^ 2) +
    36 * Cnorm ^ 2 * Ly + 36 * Lx + 30 * lam ^ 2 + 48)

theorem Z4Const_def (N B : ℕ) (Lx Ly Lt Cnorm lam : ℝ) :
    Z4Const N B Lx Ly Lt Cnorm lam =
      (N : ℝ) ^ 2 * Lt ^ 2 * (B : ℝ) * ((1 + lam ^ 2) * (18 * Cnorm ^ 4 * Ly ^ 2 +
        36 * Cnorm ^ 2 * Lx * Ly + 18 * Lx ^ 2) +
        36 * Cnorm ^ 2 * Ly + 36 * Lx + 30 * lam ^ 2 + 48) := by rfl

/-- Polynomial constant $Q_\ell = Z_1 + Z_3 + A_6 (Z_2 + Z_4) + 1$ (`Lemmas/Lemma11.tex:9`). -/
noncomputable def QConst (N B m : ℕ) (Lx Ly Lt Cnorm lam : ℝ) : ℝ :=
  Z1Const N Lx Ly Lt Cnorm + Z3Const N B Lx Ly Lt Cnorm lam +
    A6Const B m Cnorm * (Z2Const N Lx Ly Lt Cnorm + Z4Const N B Lx Ly Lt Cnorm lam) + 1

theorem QConst_def (N B m : ℕ) (Lx Ly Lt Cnorm lam : ℝ) :
    QConst N B m Lx Ly Lt Cnorm lam =
      Z1Const N Lx Ly Lt Cnorm + Z3Const N B Lx Ly Lt Cnorm lam +
        A6Const B m Cnorm * (Z2Const N Lx Ly Lt Cnorm + Z4Const N B Lx Ly Lt Cnorm lam) + 1 := by
  rfl

/-- Polynomial constant $R_\ell = Z_1 + Z_4 + A_5 + A_6 (Z_2 + Z_4)$
(`Lemmas/Lemma11.tex:10`). -/
noncomputable def RConst (N B m : ℕ) (Lx Ly Lt Cnorm lam : ℝ) : ℝ :=
  Z1Const N Lx Ly Lt Cnorm + Z4Const N B Lx Ly Lt Cnorm lam + A5Const N B Lx Ly Cnorm +
    A6Const B m Cnorm * (Z2Const N Lx Ly Lt Cnorm + Z4Const N B Lx Ly Lt Cnorm lam)

theorem RConst_def (N B m : ℕ) (Lx Ly Lt Cnorm lam : ℝ) :
    RConst N B m Lx Ly Lt Cnorm lam =
      Z1Const N Lx Ly Lt Cnorm + Z4Const N B Lx Ly Lt Cnorm lam + A5Const N B Lx Ly Cnorm +
        A6Const B m Cnorm * (Z2Const N Lx Ly Lt Cnorm + Z4Const N B Lx Ly Lt Cnorm lam) := by
  rfl

/-- Exact polynomial identity $Q_\ell = F_\ell$ (`Lemmas/Lemma11.tex:9`, `\eqref{eq:bigone_f}`). -/
theorem QConst_eq_FConst (N B m : ℕ) (Lx Ly Lt Cnorm lam : ℝ) :
    QConst N B m Lx Ly Lt Cnorm lam = FConst N B m Lx Ly Lt Cnorm lam := by
  rw [QConst_def, Z1Const_def, Z2Const_def, Z3Const_def, Z4Const_def, A6Const_def, FConst_def]
  ring

/-- Exact polynomial identity $R_\ell = G_\ell$ (`Lemmas/Lemma11.tex:10`, `\eqref{eq:bigone_g}`). -/
theorem RConst_eq_GConst (N B m : ℕ) (Lx Ly Lt Cnorm lam : ℝ) :
    RConst N B m Lx Ly Lt Cnorm lam = GConst N B m Lx Ly Lt Cnorm lam := by
  rw [RConst_def, Z1Const_def, Z2Const_def, Z4Const_def, A5Const_def, A6Const_def, GConst_def]
  ring

end Constants

/-! ### Shared Norm / Window Helpers and Anchor Descent -/

section AnchorDescent

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ}

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hdiff : 0 ≤ ∑ i ∈ s, (f a - f i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ s, (f a - f i) ^ 2 =
        (s.card : ℝ) * f a ^ 2 - 2 * f a * (∑ i ∈ s, f i) + ∑ i ∈ s, f i ^ 2 := by
      calc ∑ i ∈ s, (f a - f i) ^ 2
          = ∑ i ∈ s, (f a ^ 2 - 2 * f a * f i + f i ^ 2) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ _ ∈ s, f a ^ 2) - (∑ i ∈ s, 2 * f a * f i) + ∑ i ∈ s, f i ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * f a ^ 2 - 2 * f a * (∑ i ∈ s, f i) + ∑ i ∈ s, f i ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
    linarith

private lemma norm_le_sum_norm_piLp {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] (v : PiLp 2 F) : ‖v‖ ≤ ∑ i : ι, ‖v i‖ := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : ι, ‖v i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := F) v]
    exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun i _ ↦ norm_nonneg (v i)
  have hnn : 0 ≤ ∑ i : ι, ‖v i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (v i)
  nlinarith [norm_nonneg v]

/-- Coordinate norm bound for an $L^2$ finite product vector. -/
theorem norm_coord_le_norm_piLp {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] (v : PiLp 2 F) (i : ι) : ‖v i‖ ≤ ‖v‖ := by
  have hsq : ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := F) v]
    exact Finset.single_le_sum (f := fun j ↦ ‖v j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (v i), norm_nonneg v]

private lemma norm_sub_coord_le_sum_Ico {P : FeedbackProblem N nBlock mBlock}
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N} {x₀ : InputSpace nBlock}
    {a b : ℕ} {L R : ℤ} (hL : L ≤ (a : ℤ)) (hLb : L ≤ (b : ℤ))
    (haR : (a : ℤ) ≤ R) (hbR : (b : ℤ) ≤ R) (j : Fin N) :
    ‖trueX P epochOf γ sched x₀ a j - trueX P epochOf γ sched x₀ b j‖ ≤
      ∑ ζ ∈ Finset.Ico L R, ‖stepXInt P epochOf γ sched x₀ ζ j‖ := by
  rcases le_total b a with hba | hab
  · rw [trueX_sub_apply_eq_sum_stepXInt P epochOf γ sched x₀ hba j]
    have hsub : Finset.Ico (b : ℤ) (a : ℤ) ⊆ Finset.Ico L R := fun ζ hζ ↦ by
      rw [Finset.mem_Ico] at hζ ⊢; exact ⟨hLb.trans hζ.1, hζ.2.trans_le haR⟩
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _)
  · rw [norm_sub_rev, trueX_sub_apply_eq_sum_stepXInt P epochOf γ sched x₀ hab j]
    have hsub : Finset.Ico (a : ℤ) (b : ℤ) ⊆ Finset.Ico L R := fun ζ hζ ↦ by
      rw [Finset.mem_Ico] at hζ ⊢; exact ⟨hL.trans hζ.1, hζ.2.trans_le hbR⟩
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _)

/-- Splitting the two-block squared step sum $[k - B, k + B)$ into $\beta_k + \beta_{k+B}$. -/
theorem betaMetric_split_two_windows (P : FeedbackProblem N nBlock mBlock)
    (epochOf : ℕ → ℕ) (γ : ℕ → ℝ) (sched : AsyncSchedule N) (x₀ : InputSpace nBlock)
    (B k : ℕ) :
    ∑ ζ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) ((k : ℤ) + (B : ℤ)),
        ‖stepXInt P epochOf γ sched x₀ ζ‖ ^ 2 =
      betaMetric P epochOf γ sched x₀ B k +
        betaMetric P epochOf γ sched x₀ B (k + B) := by
  have hdisj : Disjoint (Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ))
      (Finset.Ico (k : ℤ) ((k : ℤ) + (B : ℤ))) := by
    rw [Finset.disjoint_left]; intro ζ h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
  have hunion : Finset.Ico ((k : ℤ) - (B : ℤ)) ((k : ℤ) + (B : ℤ)) =
      Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ) ∪ Finset.Ico (k : ℤ) ((k : ℤ) + (B : ℤ)) := by
    ext ζ; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj, betaMetric_def, betaMetric_def]
  congr 2; ext ζ; simp only [Finset.mem_Ico, Nat.cast_add]; omega

/-- Block-end objective bound relative to the first-computation anchor $(a, b)$
(`Lemmas/aSimilarArgument.tex:1-348`). -/
theorem obj_k_add_B_sub_anchor_le
    {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}
    {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ k : ℕ} (hℓ : ℓ ≤ T) (hepoch : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hγ0 : 0 < γ ℓ)
    (hγ_step : γ ℓ < 2 / ((3 * (N : ℝ) + 1) * (B : ℝ) * P.Lx ℓ +
      (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * ‖P.C‖ ^ 2 * P.Ly ℓ))
    {ki : Fin N → ℕ} (hki : ∀ i : Fin N, ki i ∈ Finset.Ico k (k + B)) :
    let a : InputSpace nBlock :=
      WithLp.toLp 2 fun i : Fin N ↦ trueX P epochOf γ sched x₀ (ki i + 1) i
    P.obj ℓ (trueX P epochOf γ sched x₀ (k + B)) (trueY P epochOf γ sched x₀ (k + B)) -
        P.obj ℓ a (P.C a) ≤
      P.EAt B ℓ * betaMetric P epochOf γ sched x₀ B (k + B) +
        P.EAt B ℓ * betaMetric P epochOf γ sched x₀ B k := by
  intro a
  have hPA := (isPartiallyAsynchronous_def sched B).mp hAsync
  let b : OutputSpace mBlock := P.C a
  let v : InputSpace nBlock := trueX P epochOf γ sched x₀ (k + B) - a
  have ha_mem : a ∈ P.xSet := by
    rw [P.mem_xSet_iff]; intro i
    exact (P.mem_xSet_iff.mp (trueX_mem_xSet hC hx₀ (ki i + 1))) i
  have hb_mem : b ∈ P.yBox := P.ySet_subset_yBox (P.mem_ySet_iff.mpr ⟨a, ha_mem, rfl⟩)
  have hav : a + v = trueX P epochOf γ sched x₀ (k + B) := add_sub_cancel a _
  have hbv : b + P.C v = trueY P epochOf γ sched x₀ (k + B) := by
    rw [trueY_def, ← map_add, hav]
  have hki_range : ∀ i : Fin N, k ≤ ki i ∧ ki i < k + B := fun i ↦ Finset.mem_Ico.mp (hki i)
  have hv_coord : ∀ i : Fin N, v i =
      ∑ τ ∈ Finset.Ico (ki i + 1) (k + B), stepX P epochOf γ sched x₀ τ i := fun i ↦ by
    dsimp only [v, a]
    exact trueX_sub_apply_eq_sum_stepX P epochOf γ sched x₀ (by have := hki_range i; omega) i
  have hf_step := P.f_step_le hConv hC hℓ ha_mem (hav ▸ trueX_mem_xSet hC hx₀ (k + B))
  have hg_step := P.g_step_le hConv hC hℓ hb_mem (hbv ▸ trueY_mem_yBox hC hx₀ (k + B))
  rw [hav] at hf_step; rw [hbv] at hg_step
  have hv_inner_f : ⟪v, gradient (P.f ℓ) a⟫_ℝ =
      ∑ i : Fin N, ∑ τ ∈ Finset.Ico (ki i + 1) (k + B),
        ⟪stepX P epochOf γ sched x₀ τ i, (gradient (P.f ℓ) a) i⟫_ℝ := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hv_coord i, sum_inner]
  have hv_inner_g : ⟪P.C v, gradient (P.g ℓ) b⟫_ℝ =
      ∑ i : Fin N, ∑ τ ∈ Finset.Ico (ki i + 1) (k + B),
        ⟪stepX P epochOf γ sched x₀ τ i,
          ContinuousLinearMap.adjoint (colBlock P.C i) (gradient (P.g ℓ) b)⟫_ℝ := by
    rw [← sum_colBlock_eq P.C v, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ContinuousLinearMap.adjoint_inner_right, hv_coord i, sum_inner]
  have hobj_split :
      P.obj ℓ (trueX P epochOf γ sched x₀ (k + B)) (trueY P epochOf γ sched x₀ (k + B)) -
          P.obj ℓ a b ≤
        (∑ i : Fin N, ∑ τ ∈ Finset.Ico (ki i + 1) (k + B),
            ⟪stepX P epochOf γ sched x₀ τ i, P.blockFeedbackGrad ℓ i a b⟫_ℝ) +
          ((P.Lx ℓ + P.Ly ℓ * ‖P.C‖ ^ 2) / 2) * ‖v‖ ^ 2 := by
    have hCv : ‖P.C v‖ ^ 2 ≤ ‖P.C‖ ^ 2 * ‖v‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (P.C.le_opNorm v) 2
    have hsum_fg :
        (∑ i : Fin N, ∑ τ ∈ Finset.Ico (ki i + 1) (k + B),
            ⟪stepX P epochOf γ sched x₀ τ i, (gradient (P.f ℓ) a) i⟫_ℝ) +
          (∑ i : Fin N, ∑ τ ∈ Finset.Ico (ki i + 1) (k + B),
            ⟪stepX P epochOf γ sched x₀ τ i,
              ContinuousLinearMap.adjoint (colBlock P.C i) (gradient (P.g ℓ) b)⟫_ℝ) =
          ∑ i : Fin N, ∑ τ ∈ Finset.Ico (ki i + 1) (k + B),
            ⟪stepX P epochOf γ sched x₀ τ i, P.blockFeedbackGrad ℓ i a b⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← inner_add_right, P.blockFeedbackGrad_def]
    rw [P.obj_def, P.obj_def]
    have hLy := (P.Ly_pos hConv hC hℓ).le
    nlinarith [mul_le_mul_of_nonneg_left hCv (div_nonneg hLy zero_le_two)]
  let S_after : ℝ :=
    ∑ i : Fin N, ∑ τ ∈ Finset.Ico (ki i + 1) (k + B), ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2
  have hv_sq : ‖v‖ ^ 2 ≤ (B : ℝ) * S_after := by
    rw [PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock) v]
    calc ∑ i : Fin N, ‖v i‖ ^ 2
        ≤ ∑ i : Fin N, (∑ τ ∈ Finset.Ico (ki i + 1) (k + B),
            ‖stepX P epochOf γ sched x₀ τ i‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hv_coord i]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ∑ i : Fin N, ((Finset.Ico (ki i + 1) (k + B)).card : ℝ) *
            ∑ τ ∈ Finset.Ico (ki i + 1) (k + B), ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ sq_sum_le_card_mul_sum_sq _ _
      _ ≤ ∑ i : Fin N, (B : ℝ) *
            ∑ τ ∈ Finset.Ico (ki i + 1) (k + B), ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hcard : (Finset.Ico (ki i + 1) (k + B)).card ≤ B := by
            rw [Nat.card_Ico]; have := hki_range i; omega
          exact_mod_cast hcard
      _ = (B : ℝ) * S_after := by rw [← Finset.mul_sum]
  let W_sq : ℝ :=
    betaMetric P epochOf γ sched x₀ B k + betaMetric P epochOf γ sched x₀ B (k + B)
  have hinner_term : ∀ (i : Fin N) (τ : ℕ), τ ∈ Finset.Ico (ki i + 1) (k + B) →
      ⟪stepX P epochOf γ sched x₀ τ i, P.blockFeedbackGrad ℓ i a b⟫_ℝ ≤
        -(1 / γ ℓ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 +
          ((P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2) *
            (2 * (B : ℝ) * (N : ℝ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 + W_sq) := by
    intro i τ hτ
    have hτ_range := Finset.mem_Ico.mp hτ
    have hτ_k : τ ∈ Finset.Ico k (k + B) :=
      Finset.mem_Ico.mpr ⟨by have := hki_range i; omega, hτ_range.2⟩
    have hepoch_τ : epochOf τ = ℓ := hepoch τ hτ_k
    have hproj := lemma3_projection (sched := sched) hC hx₀ (hepoch_τ.symm ▸ hγ0) i
    rw [hepoch_τ] at hproj
    let xi := onboardX P epochOf γ sched x₀ i τ
    let yi := onboardY P epochOf γ sched x₀ i τ
    have hdiff_grad :
        ‖P.blockFeedbackGrad ℓ i a b - P.blockFeedbackGrad ℓ i xi yi‖ ≤
          P.Lx ℓ * ‖a - xi‖ + ‖P.C‖ * P.Ly ℓ * ‖b - yi‖ := by
      rw [P.blockFeedbackGrad_def, P.blockFeedbackGrad_def, add_sub_add_comm, ← map_sub]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_coord_le_norm_piLp (gradient (P.f ℓ) a - gradient (P.f ℓ) xi) i).trans
          (P.norm_gradient_f_sub_le hConv hC hℓ ha_mem (onboardX_mem_xSet hC hx₀ i τ))
      · have hadj : ‖ContinuousLinearMap.adjoint (colBlock P.C i)
              (gradient (P.g ℓ) b - gradient (P.g ℓ) yi)‖ ≤
            ‖P.C‖ * ‖gradient (P.g ℓ) b - gradient (P.g ℓ) yi‖ := by
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [ContinuousLinearMap.adjoint.norm_map]
          exact mul_le_mul_of_nonneg_right (norm_colBlock_le P.C i) (norm_nonneg _)
        exact hadj.trans (by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left
            (P.norm_gradient_g_sub_le hConv hC hℓ hb_mem (onboardY_mem_yBox hC hx₀ i τ))
            (norm_nonneg P.C))
    let Tτ : Finset ℤ := Finset.Ico ((τ : ℤ) - (B : ℤ)) ((k : ℤ) + (B : ℤ))
    have hTτ_sub : Tτ ⊆ Finset.Ico ((k : ℤ) - (B : ℤ)) ((k : ℤ) + (B : ℤ)) := fun ζ hζ ↦ by
      rw [Finset.mem_Ico] at hζ ⊢; have := hki_range i; omega
    have hTτ_card : Tτ.card ≤ 2 * B := by
      rw [Int.card_Ico]; have := hki_range i; omega
    have ha_xi : ‖a - xi‖ ≤ ∑ j : Fin N, ∑ ζ ∈ Tτ, ‖stepXInt P epochOf γ sched x₀ ζ j‖ := by
      refine (norm_le_sum_norm_piLp (a - xi)).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have htau := hPA.2.2.2.1 i j τ
      have hkj := hki_range j
      rw [PiLp.sub_apply, onboardX_apply_of_le P epochOf γ sched x₀ htau.2]
      exact norm_sub_coord_le_sum_Ico (by omega) (by omega) (by omega) (by omega) j
    have hb_yi : ‖b - yi‖ ≤
        (N : ℝ) * ‖P.C‖ * ∑ p' : Fin N, ∑ ζ ∈ Tτ, ‖stepXInt P epochOf γ sched x₀ ζ p'‖ := by
      calc ‖b - yi‖ ≤ ∑ j : Fin N, ‖b j - yi j‖ := norm_le_sum_norm_piLp (b - yi)
        _ ≤ ∑ _ : Fin N,
              ‖P.C‖ * ∑ p' : Fin N, ∑ ζ ∈ Tτ, ‖stepXInt P epochOf γ sched x₀ ζ p'‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hmu := hPA.2.2.2.2 i j τ
            have hbj : b j - yi j = rowBlock P.C j
                (a - trueX P epochOf γ sched x₀ (sched.mu i j τ)) := by
              dsimp only [b, yi]
              rw [onboardY_apply_of_le P epochOf γ sched x₀ hmu.2, trueY_def, ← rowBlock_apply,
                ← rowBlock_apply, ← map_sub]
            rw [hbj]
            refine (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (norm_rowBlock_le P.C j) ?_ (norm_nonneg _) (norm_nonneg P.C))
            refine (norm_le_sum_norm_piLp _).trans (Finset.sum_le_sum fun p' _ ↦ ?_)
            have hkp := hki_range p'
            exact norm_sub_coord_le_sum_Ico (by omega) (by omega) (by omega) (by omega) p'
        _ = (N : ℝ) * ‖P.C‖ * ∑ p' : Fin N, ∑ ζ ∈ Tτ, ‖stepXInt P epochOf γ sched x₀ ζ p'‖ := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hS_sum :
        ∑ j : Fin N, ∑ ζ ∈ Tτ, (‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 +
            ‖stepXInt P epochOf γ sched x₀ ζ j‖ ^ 2) ≤
          2 * (B : ℝ) * (N : ℝ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 + W_sq := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h1 : (N : ℝ) * ((Tτ.card : ℝ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2) ≤
          2 * (B : ℝ) * (N : ℝ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 := by
        have hcr : (Tτ.card : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hTτ_card
        calc (N : ℝ) * ((Tτ.card : ℝ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2)
            = (Tτ.card : ℝ) * ((N : ℝ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2) := by ring
          _ ≤ 2 * (B : ℝ) * ((N : ℝ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hcr (by positivity)
          _ = 2 * (B : ℝ) * (N : ℝ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 := by ring
      have h2 : ∑ j : Fin N, ∑ ζ ∈ Tτ, ‖stepXInt P epochOf γ sched x₀ ζ j‖ ^ 2 ≤ W_sq := by
        rw [Finset.sum_comm]
        calc ∑ ζ ∈ Tτ, ∑ j : Fin N, ‖stepXInt P epochOf γ sched x₀ ζ j‖ ^ 2
            = ∑ ζ ∈ Tτ, ‖stepXInt P epochOf γ sched x₀ ζ‖ ^ 2 :=
              Finset.sum_congr rfl fun ζ _ ↦
                (PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock) _).symm
          _ ≤ ∑ ζ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) ((k : ℤ) + (B : ℤ)),
                ‖stepXInt P epochOf γ sched x₀ ζ‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hTτ_sub fun _ _ _ ↦ sq_nonneg _
          _ = W_sq := betaMetric_split_two_windows P epochOf γ sched x₀ B k
      linarith
    have hprod_le :
        ‖stepX P epochOf γ sched x₀ τ i‖ * (P.Lx ℓ * ‖a - xi‖ + ‖P.C‖ * P.Ly ℓ * ‖b - yi‖) ≤
          ((P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2) *
            (2 * (B : ℝ) * (N : ℝ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 + W_sq) := by
      have hLx0 := (P.Lx_pos hConv hC hℓ).le
      have hLy0 := (P.Ly_pos hConv hC hℓ).le
      have hcomb : P.Lx ℓ * ‖a - xi‖ + ‖P.C‖ * P.Ly ℓ * ‖b - yi‖ ≤
          (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) *
            ∑ j : Fin N, ∑ ζ ∈ Tτ, ‖stepXInt P epochOf γ sched x₀ ζ j‖ := by
        have h1 := mul_le_mul_of_nonneg_left ha_xi hLx0
        have h2 := mul_le_mul_of_nonneg_left hb_yi (mul_nonneg (norm_nonneg P.C) hLy0)
        linarith
      have hmul : ‖stepX P epochOf γ sched x₀ τ i‖ *
            (P.Lx ℓ * ‖a - xi‖ + ‖P.C‖ * P.Ly ℓ * ‖b - yi‖) ≤
          (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) *
            ∑ j : Fin N, ∑ ζ ∈ Tτ,
              (‖stepX P epochOf γ sched x₀ τ i‖ * ‖stepXInt P epochOf γ sched x₀ ζ j‖) := by
        refine (mul_le_mul_of_nonneg_left hcomb (norm_nonneg _)).trans_eq ?_
        simp_rw [← Finset.mul_sum]; ring
      have hamgm :
          ∑ j : Fin N, ∑ ζ ∈ Tτ,
              (‖stepX P epochOf γ sched x₀ τ i‖ * ‖stepXInt P epochOf γ sched x₀ ζ j‖) ≤
            (1 / 2) * (2 * (B : ℝ) * (N : ℝ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 + W_sq) := by
        calc ∑ j : Fin N, ∑ ζ ∈ Tτ,
                (‖stepX P epochOf γ sched x₀ τ i‖ * ‖stepXInt P epochOf γ sched x₀ ζ j‖)
            ≤ ∑ j : Fin N, ∑ ζ ∈ Tτ,
                ((1 / 2 : ℝ) * (‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 +
                  ‖stepXInt P epochOf γ sched x₀ ζ j‖ ^ 2)) :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun ζ _ ↦ by
                nlinarith [sq_nonneg (‖stepX P epochOf γ sched x₀ τ i‖ -
                  ‖stepXInt P epochOf γ sched x₀ ζ j‖)]
          _ = (1 / 2) * ∑ j : Fin N, ∑ ζ ∈ Tτ,
                (‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 +
                  ‖stepXInt P epochOf γ sched x₀ ζ j‖ ^ 2) := by
              simp_rw [← Finset.mul_sum]
          _ ≤ (1 / 2) * (2 * (B : ℝ) * (N : ℝ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 + W_sq) :=
              mul_le_mul_of_nonneg_left hS_sum (by positivity)
      have hcoef : 0 ≤ P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2 := by positivity
      calc ‖stepX P epochOf γ sched x₀ τ i‖ * (P.Lx ℓ * ‖a - xi‖ + ‖P.C‖ * P.Ly ℓ * ‖b - yi‖)
          ≤ (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) *
              ((1 / 2) * (2 * (B : ℝ) * (N : ℝ) *
                ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 + W_sq)) :=
            hmul.trans (mul_le_mul_of_nonneg_left hamgm hcoef)
        _ = ((P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2) *
              (2 * (B : ℝ) * (N : ℝ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 + W_sq) := by ring
    have hsplit_inner : ⟪stepX P epochOf γ sched x₀ τ i, P.blockFeedbackGrad ℓ i a b⟫_ℝ =
        ⟪stepX P epochOf γ sched x₀ τ i, P.blockFeedbackGrad ℓ i xi yi⟫_ℝ +
          ⟪stepX P epochOf γ sched x₀ τ i,
            P.blockFeedbackGrad ℓ i a b - P.blockFeedbackGrad ℓ i xi yi⟫_ℝ := by
      rw [← inner_add_right]; simp
    have hcs : ⟪stepX P epochOf γ sched x₀ τ i,
          P.blockFeedbackGrad ℓ i a b - P.blockFeedbackGrad ℓ i xi yi⟫_ℝ ≤
        ‖stepX P epochOf γ sched x₀ τ i‖ * (P.Lx ℓ * ‖a - xi‖ + ‖P.C‖ * P.Ly ℓ * ‖b - yi‖) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hdiff_grad (norm_nonneg _))
    linarith
  let c_E : ℝ := (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2
  have hsum_inner :
      ∑ i : Fin N, ∑ τ ∈ Finset.Ico (ki i + 1) (k + B),
          ⟪stepX P epochOf γ sched x₀ τ i, P.blockFeedbackGrad ℓ i a b⟫_ℝ ≤
        (-(1 / γ ℓ) + 2 * (B : ℝ) * (N : ℝ) * c_E) * S_after + P.EAt B ℓ * W_sq := by
    have h_raw :
        ∑ i : Fin N, ∑ τ ∈ Finset.Ico (ki i + 1) (k + B),
            (-(1 / γ ℓ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 +
              c_E * (2 * (B : ℝ) * (N : ℝ) * ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 + W_sq)) =
          (-(1 / γ ℓ) + 2 * (B : ℝ) * (N : ℝ) * c_E) * S_after +
            (c_E * ∑ i : Fin N, ((Finset.Ico (ki i + 1) (k + B)).card : ℝ)) * W_sq := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        S_after]
      rw [← Finset.sum_mul]; ring
    have h_card : c_E * ∑ i : Fin N, ((Finset.Ico (ki i + 1) (k + B)).card : ℝ) ≤ P.EAt B ℓ := by
      rw [P.EAt_def, EConst_def]
      have hsum_c : ∑ i : Fin N, ((Finset.Ico (ki i + 1) (k + B)).card : ℝ) ≤
          (N : ℝ) * (B : ℝ) := by
        calc ∑ i : Fin N, ((Finset.Ico (ki i + 1) (k + B)).card : ℝ)
            ≤ ∑ _ : Fin N, (B : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have hc : (Finset.Ico (ki i + 1) (k + B)).card ≤ B := by
                rw [Nat.card_Ico]; have := hki_range i; omega
              exact_mod_cast hc
          _ = (N : ℝ) * (B : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      have hc_nn : 0 ≤ c_E := by
        dsimp only [c_E]; have := (P.Lx_pos hConv hC hℓ).le
        have := (P.Ly_pos hConv hC hℓ).le; positivity
      exact (mul_le_mul_of_nonneg_left hsum_c hc_nn).trans_eq (by dsimp [c_E]; ring)
    have hW_nn : 0 ≤ W_sq :=
      add_nonneg (betaMetric_nonneg _ _ _ _ _ _ _) (betaMetric_nonneg _ _ _ _ _ _ _)
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun τ hτ ↦
      hinner_term i τ hτ).trans
      (h_raw ▸ add_le_add le_rfl (mul_le_mul_of_nonneg_right h_card hW_nn))
  have hS_coef_nonpos : -(1 / γ ℓ) + 2 * (B : ℝ) * (N : ℝ) * c_E +
      (B : ℝ) * ((P.Lx ℓ + P.Ly ℓ * ‖P.C‖ ^ 2) / 2) ≤ 0 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (P.hasPolyhedralConstraints_def.mp hC).1
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hPA.1
    have hLx := P.Lx_pos hConv hC hℓ; have hLy := P.Ly_pos hConv hC hℓ
    have hden_pos : 0 < (3 * (N : ℝ) + 1) * (B : ℝ) * P.Lx ℓ +
        (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * ‖P.C‖ ^ 2 * P.Ly ℓ := by positivity
    have hlt_inv : ((3 * (N : ℝ) + 1) * (B : ℝ) * P.Lx ℓ +
        (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * ‖P.C‖ ^ 2 * P.Ly ℓ) / 2 < 1 / γ ℓ := by
      rw [lt_div_iff₀ hγ0]; have := (lt_div_iff₀ hden_pos).mp hγ_step; linarith
    have h_sub : ((3 * (N : ℝ) + 1) * (B : ℝ) * P.Lx ℓ +
          (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * ‖P.C‖ ^ 2 * P.Ly ℓ) / 2 -
        (2 * (B : ℝ) * (N : ℝ) * c_E + (B : ℝ) * ((P.Lx ℓ + P.Ly ℓ * ‖P.C‖ ^ 2) / 2)) =
        ((B : ℝ) * (N : ℝ) * P.Lx ℓ + (B : ℝ) * (N : ℝ) ^ 2 * ‖P.C‖ ^ 2 * P.Ly ℓ) / 2 := by
      dsimp only [c_E]; ring
    have : 0 ≤ ((B : ℝ) * (N : ℝ) * P.Lx ℓ +
        (B : ℝ) * (N : ℝ) ^ 2 * ‖P.C‖ ^ 2 * P.Ly ℓ) / 2 := by positivity
    linarith
  have hv_coef : 0 ≤ (P.Lx ℓ + P.Ly ℓ * ‖P.C‖ ^ 2) / 2 := by
    have := (P.Lx_pos hConv hC hℓ).le; have := (P.Ly_pos hConv hC hℓ).le; positivity
  have hS_nn : 0 ≤ S_after :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfinal_drop := mul_nonpos_of_nonpos_of_nonneg hS_coef_nonpos hS_nn
  have hmul_v := mul_le_mul_of_nonneg_left hv_sq hv_coef
  have hcomb : P.obj ℓ (trueX P epochOf γ sched x₀ (k + B))
      (trueY P epochOf γ sched x₀ (k + B)) - P.obj ℓ a b ≤ P.EAt B ℓ * W_sq := by linarith
  exact hcomb.trans_eq (by dsimp only [W_sq]; ring)

end AnchorDescent

end Papers.arxiv_2312_00646
