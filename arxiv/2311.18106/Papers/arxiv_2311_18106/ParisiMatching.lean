module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Generic proving of
   replica symmetry breaking", arXiv:2311.18106 (v1), https://arxiv.org/abs/2311.18106. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18106.PerceptronSpecialization
public import Papers.arxiv_2311_18106.ScalarChannelDecoupling

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Matching Parisi Ansatz $r$-RSB Predictions (Section 3.1, Theorem 4)

Formalizes Section 3.1 and Theorem 4 of Mihailo Stojnic, *Generic proving of replica symmetry
breaking*,
`arXiv:2311.18106v1`, under standard Lean axioms:

1. **Endpoint $t = 1, s = 1$ identity**: `flPsiS_one_eq_bilinearFreeEnergyN`
   and `lim_flPsiS_one_eq_bilinearFreeEnergy`, showing $\psi_S(\dots, 1, 1) = f_{\mathrm{sq}, n}$
   identically at every finite $n$.
2. **Parisi-to-sfl-RDT indexation**: `rsbToFlOverlap` and `rsbToFlM`,
   implementing $p_k \leftrightarrow \bar{\mathbf{p}}_{r+1-k}$,
   $\bar{q}_k \leftrightarrow \bar{\mathbf{q}}_{r+1-k}$, and
   $m_k \leftrightarrow \bar{\mathbf{m}}_{r+2-k}$ with boundary values
   $p_{r+1} = \bar{q}_{r+1} = m_{r+1} = 1$ and $p_{-1} = \bar{q}_{-1} = 0$.
3. **Endpoint $t = 0, s = 1$ cascade & trace matching (`\label{eq:match3}`–`\label{eq:match7}`)**:
   `flPsiS_zero_rsbToFl_eq_parisiVecCascade`, `sum_rsbToFl_pq_diff_mul_m_eq_parisiTraceLimitCore`,
   `flPsi1_zero_rsbToFl_eq_parisiFreeEnergyExpandedN`, and
   `flPsi1_zero_rsbToFl_eq_parisiFreeEnergyCompactN`.
4. **Stationarity transport (`\label{eq:match2}` $\leftrightarrow$ `\label{eq:saip4}`)**:
   `hasDerivAt_parisiFreeEnergyExpandedN_p_eq_flPsi1DerivP`,
   `hasDerivAt_parisiFreeEnergyExpandedN_q_eq_flPsi1DerivQ`, and
   `hasDerivAt_parisiFreeEnergyExpandedN_m_eq_flPsi1DerivM`.
5. **Theorem 4 & end-to-end non-vacuity**:
   `thm4_parisi_matching_tendsto`, `thm4_parisi_matching_freeEnergy_eq`, and concrete non-vacuity
   instantiation `thm4_nonvacuity_posConstFamily`.

## Source correspondence

In `genprovrsb.tex` (`arXiv:2311.18106v1`), Section 3.1
(`\label{sec:rrsbmatch}`, lines 1798–1878):
- Eq.: `flPsiS_one_eq_bilinearFreeEnergyN`,
  `lim_flPsiS_one_eq_bilinearFreeEnergy`.
- Eq.: `hasDerivAt_parisiFreeEnergyExpandedN_p_eq_flPsi1DerivP`,
  `hasDerivAt_parisiFreeEnergyExpandedN_q_eq_flPsi1DerivQ`,
  `hasDerivAt_parisiFreeEnergyExpandedN_m_eq_flPsi1DerivM`.
- Eq.: `rsbToFlOverlap`, `rsbToFlM`, `flCascadeM_rsbToFlM`.
- Eqs. (`\label{eq:match3}`–`\label{eq:match7}`): `flPsiS_zero_rsbToFl_eq_parisiVecCascade`,
  `sum_rsbToFl_pq_diff_mul_m_eq_parisiTraceLimitCore`,
  `flPsi1_zero_rsbToFl_eq_parisiFreeEnergyExpandedN`,
  `flPsi1_zero_rsbToFl_eq_parisiFreeEnergyCompactN`.
- Theorem 4 (`\label{thm:thm7}`, Eq. `\label{eq:thm7eq1}`): `thm4_parisi_matching_tendsto`,
  `thm4_parisi_matching_freeEnergy_eq`.

## Formalization Notes

In intermediate display Eq. (`\label{eq:match5}`, line 1837), the leading minus sign in front of
$\frac{\beta}{2\sqrt{n}} \sum_{k=1}^{r+1} (\bar{\mathbf{p}}_{k-1}(0)\bar{\mathbf{q}}_{k-1}(0) -
\bar{\mathbf{p}}_k(0)\bar{\mathbf{q}}_k(0)) \bar{\mathbf{m}}_k(0)$ is omitted; it is restored ten
lines later in Eq. (`\label{eq:match7}`, lines 1851 & 1857), matching Eq.
(`\label{eq:rrsbfinalfreeenergycompsqrt}`, line 1573). Witnessed on genuine unit-norm carriers by
`eq_match5_printed_sign_counterexample`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_18106

/-! ### 1. Endpoint $t = 1, s = 1$ Identity -/

/-- Exact finite-$n$ evaluation of `flPsiS` at `(s = 1, t = 1)`: all inner
Gaussian weights vanish and the outer shift reduces to the pure bilinear Hamiltonian, yielding
`bilinearFreeEnergyN β x y`. -/
theorem flPsiS_one_eq_bilinearFreeEnergyN {mDim n l : ℕ}
    (x : Fin l → Fin n → ℝ) (y : Fin l → Fin mDim → ℝ)
    (r : ℕ) (p q m : Fin (r + 2) → ℝ) (β : ℝ)
    (hm : ∀ i : Fin r, 0 < m i.succ.castSucc) :
    flPsiS x y r p q m β 1 1 = bilinearFreeEnergyN β x y := by
  have hmc : ∀ i : Fin r, 0 < flCascadeM r m i := flCascadeM_pos hm
  have hσ0 : flInnerSigmaS mDim n r p q 1 = fun _ _ ↦ 0 := by
    ext i α
    simp only [flInnerSigmaS_def, sub_self, Real.sqrt_zero, zero_mul]
    rcases (flGaussEquiv mDim n).symm α with _ | (_ | (_ | _)) <;> rfl
  let eG : Fin mDim × Fin n ↪ Fin (flGaussDim mDim n) :=
    ⟨fun ij ↦ flGaussEquiv mDim n (Sum.inl ij),
      fun _ _ h ↦ Sum.inl.inj ((flGaussEquiv mDim n).injective h)⟩
  have hout (z : Fin (flGaussDim mDim n) → ℝ) (q_idx : Fin l × Fin l) :
      cascadeShift (flBasisTable x y) (flOuterWeightS mDim n r p q 1) z q_idx =
        bilinearHamiltonian (toMatrix fun ij ↦ z (eG ij)) (x q_idx.1) (y q_idx.2) := by
    rw [cascadeShift_def, sum_flGaussDim]
    have hG (ij : Fin mDim × Fin n) :
        flOuterWeightS mDim n r p q 1 (flGaussEquiv mDim n (Sum.inl ij)) = 1 := by
      simp [flOuterWeightS_def]
    have hu4 : flOuterWeightS mDim n r p q 1 (flGaussEquiv mDim n (Sum.inr (Sum.inl ()))) = 0 := by
      simp [flOuterWeightS_def]
    have hu2 (i : Fin mDim) :
        flOuterWeightS mDim n r p q 1
          (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))) = 0 := by
      simp [flOuterWeightS_def]
    have hh (j : Fin n) :
        flOuterWeightS mDim n r p q 1
          (flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j)))) = 0 := by
      simp [flOuterWeightS_def]
    simp only [hG, one_mul, flBasisTable_G, hu4, hu2, hh, zero_mul, Finset.sum_const_zero,
      add_zero, bilinearHamiltonian_def, Fintype.sum_prod_type, toMatrix_apply]
    have heG (ij : Fin mDim × Fin n) : eG ij = flGaussEquiv mDim n (Sum.inl ij) := rfl
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [heG]; ring
  rw [flPsiS_def, abs_one, mul_one, hσ0]
  have hpt (z : Fin (flGaussDim mDim n) → ℝ) :
      liftedCascade (flGaussDim mDim n) l β 1 (flBasisTable x y) r (flCascadeM r m)
        (fun _ _ ↦ 0)
        (fun q_idx ↦ cascadeShift (flBasisTable x y) (flOuterWeightS mDim n r p q 1) z q_idx) =
      Real.log (bilinearPartition β (toMatrix fun ij ↦ z (eG ij)) x y) := by
    rw [liftedCascade_zero_weights β 1 _ hmc, funext (hout z), liftedLogZ_one_bilinearHamiltonian]
  simp_rw [hpt]
  rw [integral_gaussVecCascade_emb_gaussMat eG
      (fun g ↦ Real.log (bilinearPartition β (toMatrix g) x y)),
    ← bilinearFreeEnergyN_def]

/-- Thermodynamic-limit form of Eq.:
$\lim_{n \to \infty} \psi_S(\mathcal{X}_n, \mathcal{Y}_n, \bar{\mathbf{p}}_n(1),
\bar{\mathbf{q}}_n(1), \bar{\mathbf{m}}_n(1), \beta_n, 1, 1) = f_{\mathrm{sq}}(\beta)$. -/
theorem lim_flPsiS_one_eq_bilinearFreeEnergy (mSeq lSeq : ℕ → ℕ)
    (r : ℕ) (β : ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ)
    (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    {p_1 q_1 m_1 : ℕ → Fin (r + 2) → ℝ}
    (hm : ∀ᶠ n in atTop, ∀ i : Fin r, 0 < m_1 n i.succ.castSucc) :
    limUnder atTop (fun n ↦ flPsiS (x n) (y n) r (p_1 n) (q_1 n) (m_1 n) (β n) 1 1) =
      bilinearFreeEnergy mSeq lSeq β x y := by
  have hev : (fun n ↦ flPsiS (x n) (y n) r (p_1 n) (q_1 n) (m_1 n) (β n) 1 1) =ᶠ[atTop]
      fun n ↦ bilinearFreeEnergyN (β n) (x n) (y n) := by
    filter_upwards [hm] with n hmn
    exact flPsiS_one_eq_bilinearFreeEnergyN (x n) (y n) r (p_1 n) (q_1 n) (m_1 n) (β n) hmn
  rw [bilinearFreeEnergy_def]
  dsimp only [limUnder]
  rw [Filter.map_congr hev]

/-! ### 2. Indexation Maps and $t = 0$ Matching (`\label{eq:match3}`–`7`) -/

/-- Maps an $r$-RSB overlap vector `p_rsb : Fin (r + 1) → ℝ` ($p_0, \dots, p_r$) to the
`(r + 1)`-level sfl-RDT overlap vector `Fin (r + 3) → ℝ` via Eq.:
$\bar{\mathbf{p}}_0 = 1$, $\bar{\mathbf{p}}_{k+1} = p_{r-k}$, $\bar{\mathbf{p}}_{r+2} = 0$. -/
def rsbToFlOverlap (r : ℕ) (p_rsb : Fin (r + 1) → ℝ) (j : Fin (r + 3)) : ℝ :=
  if hj0 : j.val = 0 then 1
  else if hjl : j.val ≤ r + 1 then p_rsb ⟨r + 1 - j.val, by omega⟩
  else 0

lemma rsbToFlOverlap_def (r : ℕ) (p_rsb : Fin (r + 1) → ℝ) (j : Fin (r + 3)) :
    rsbToFlOverlap r p_rsb j =
      if hj0 : j.val = 0 then 1
      else if hjl : j.val ≤ r + 1 then p_rsb ⟨r + 1 - j.val, by omega⟩
      else 0 := by rfl

@[simp] lemma rsbToFlOverlap_zero (r : ℕ) (p_rsb : Fin (r + 1) → ℝ) :
    rsbToFlOverlap r p_rsb 0 = 1 := by simp [rsbToFlOverlap_def]

@[simp] lemma rsbToFlOverlap_last (r : ℕ) (p_rsb : Fin (r + 1) → ℝ) :
    rsbToFlOverlap r p_rsb (Fin.last (r + 2)) = 0 := by simp [rsbToFlOverlap_def, Fin.last]

lemma rsbToFlOverlap_succ_castSucc (r : ℕ) (p_rsb : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    rsbToFlOverlap r p_rsb k.succ.castSucc = p_rsb ⟨r - k.val, by omega⟩ := by
  have hne : k.succ.castSucc.val ≠ 0 := by simp
  have hle : k.succ.castSucc.val ≤ r + 1 := by simp; omega
  simp only [rsbToFlOverlap_def, hne, hle, ↓reduceDIte]
  congr 1; exact Fin.ext (by simp)

/-- Maps an $r$-RSB Parisi exponent vector `m_rsb : Fin r → ℝ` ($m_1, \dots, m_r$) to the
`(r + 1)`-level sfl-RDT exponent vector `Fin (r + 3) → ℝ` via Eq.:
$\bar{\mathbf{m}}_0 = \bar{\mathbf{m}}_1 = 1$, $\bar{\mathbf{m}}_{i+2} = m_{r-i}$,
$\bar{\mathbf{m}}_{r+2} = 0$. -/
def rsbToFlM (r : ℕ) (m_rsb : Fin r → ℝ) (j : Fin (r + 3)) : ℝ :=
  if hj1 : j.val ≤ 1 then 1
  else if hjl : j.val ≤ r + 1 then m_rsb ⟨r + 1 - j.val, by omega⟩
  else 0

lemma rsbToFlM_def (r : ℕ) (m_rsb : Fin r → ℝ) (j : Fin (r + 3)) :
    rsbToFlM r m_rsb j =
      if hj1 : j.val ≤ 1 then 1
      else if hjl : j.val ≤ r + 1 then m_rsb ⟨r + 1 - j.val, by omega⟩
      else 0 := by rfl

@[simp] lemma rsbToFlM_zero (r : ℕ) (m_rsb : Fin r → ℝ) :
    rsbToFlM r m_rsb 0 = 1 := by simp [rsbToFlM_def]

@[simp] lemma rsbToFlM_one_val (r : ℕ) (m_rsb : Fin r → ℝ) :
    rsbToFlM r m_rsb 1 = 1 := by
  simp [rsbToFlM_def]

lemma rsbToFlM_one (r : ℕ) (m_rsb : Fin r → ℝ) :
    rsbToFlM r m_rsb (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)).succ.castSucc = 1 := by
  simp [rsbToFlM_def]

@[simp] lemma rsbToFlM_last (r : ℕ) (m_rsb : Fin r → ℝ) :
    rsbToFlM r m_rsb (Fin.last (r + 2)) = 0 := by
  simp [rsbToFlM_def, Fin.last]

lemma rsbToFlM_succ_succ_castSucc (r : ℕ) (m_rsb : Fin r → ℝ) (i : Fin r) :
    rsbToFlM r m_rsb i.succ.succ.castSucc = m_rsb ⟨r - 1 - i.val, by omega⟩ := by
  have h1 : ¬ i.succ.succ.castSucc.val ≤ 1 := by simp
  have h2 : i.succ.succ.castSucc.val ≤ r + 1 := by simp
  simp only [rsbToFlM_def, h1, h2, ↓reduceDIte]
  congr 1; exact Fin.ext (by simp; omega)

/-- Under `rsbToFlM`, the reversed inner cascade vector `flCascadeM (r + 1)` equals
`Fin.snoc m_rsb 1`. -/
theorem flCascadeM_rsbToFlM (r : ℕ) (m_rsb : Fin r → ℝ) :
    flCascadeM (r + 1) (rsbToFlM r m_rsb) = Fin.snoc (α := fun _ ↦ ℝ) m_rsb 1 := by
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [Fin.snoc_last, flCascadeM_def]
    simp [Fin.last, rsbToFlM_def]
  · rw [Fin.snoc_castSucc, flCascadeM_def]
    have h1 : ¬ ((r + 1) - i.castSucc.val) ≤ 1 := by simp; omega
    have h2 : (r + 1) - i.castSucc.val ≤ r + 1 := by omega
    simp only [rsbToFlM_def, h1, h2, ↓reduceDIte]
    congr 1; exact Fin.ext (by simp; omega)

lemma rsbToFlM_interior_pos {r : ℕ} {m_rsb : Fin r → ℝ} (hm : ∀ i : Fin r, 0 < m_rsb i)
    (k₁ : Fin (r + 1)) : 0 < rsbToFlM r m_rsb k₁.succ.castSucc := by
  by_cases hk0 : k₁.val = 0
  · have hkeq : k₁ = ⟨0, Nat.succ_pos r⟩ := Fin.ext hk0
    rw [hkeq, rsbToFlM_one]; exact zero_lt_one
  · have hlt := k₁.isLt
    have h1 : ¬ k₁.succ.castSucc.val ≤ 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have h2 : k₁.succ.castSucc.val ≤ r + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    simp only [rsbToFlM_def, h1, h2, ↓reduceDIte]
    exact hm _

private lemma flStepB_rsbToFlOverlap_eq (r : ℕ) (p_rsb : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    flStepB (r + 1) (rsbToFlOverlap r p_rsb) ⟨r - k.val, by omega⟩ =
      parisiAlphaStep r 1 p_rsb ⟨r - k.val, by omega⟩ := by
  rw [flStepB_def, parisiAlphaStep_def]
  by_cases h0 : r - k.val = 0
  · simp only [h0, ↓reduceDIte, one_mul]
    have hc : (⟨0, by omega⟩ : Fin (r + 2)).castSucc = 0 := rfl
    have hs : (⟨0, by omega⟩ : Fin (r + 2)).succ =
        (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)).succ.castSucc := rfl
    rw [hc, hs, rsbToFlOverlap_zero, rsbToFlOverlap_succ_castSucc]
    have hl : (⟨r - (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)).val, by omega⟩ : Fin (r + 1)) =
        Fin.last r := by ext; simp [Fin.last]
    rw [hl]
  · have hle : r - k.val ≤ r := Nat.sub_le r k.val
    simp only [h0, hle, ↓reduceDIte, one_mul]
    let j1 : Fin (r + 1) := ⟨r - k.val - 1, by omega⟩
    let j2 : Fin (r + 1) := ⟨r - k.val, by omega⟩
    have hc : (⟨r - k.val, by omega⟩ : Fin (r + 2)).castSucc = j1.succ.castSucc :=
      Fin.ext (by simp [j1]; omega)
    have hs : (⟨r - k.val, by omega⟩ : Fin (r + 2)).succ = j2.succ.castSucc :=
      Fin.ext (by simp [j2])
    rw [hc, hs, rsbToFlOverlap_succ_castSucc, rsbToFlOverlap_succ_castSucc]
    have ha1 : (⟨r - j1.val, by omega⟩ : Fin (r + 1)) = ⟨r + 1 - (r - k.val), by omega⟩ := by
      ext; dsimp [j1]; omega
    have ha2 : (⟨r - j2.val, by omega⟩ : Fin (r + 1)) = ⟨r - (r - k.val), by omega⟩ := by
      ext; dsimp [j2]
    rw [ha1, ha2]

/-- Exact finite-$n$ matching of $\psi_S$ at `(s = 1, t = 0)` with the sum of vector Parisi
cascades. -/
theorem flPsiS_zero_rsbToFl_eq_parisiVecCascade {mDim n l : ℕ} [NeZero l]
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
    (r : ℕ) (β : ℝ) {m_rsb : Fin r → ℝ} (hm : ∀ k : Fin r, 0 < m_rsb k)
    (p_rsb q_rsb : Fin (r + 1) → ℝ) :
    flPsiS x y (r + 1) (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb)
        (rsbToFlM r m_rsb) β 1 0 =
      (β * √(n : ℝ))⁻¹ *
        (parisiVecCascade y r β m_rsb p_rsb + parisiVecCascade x r β m_rsb q_rsb) := by
  let eSep : Fin mDim ⊕ Fin n ↪ Fin (flGaussDim mDim n) :=
    ⟨fun s ↦ match s with
      | Sum.inl i => flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i)))
      | Sum.inr j => flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j))),
     fun s₁ s₂ h ↦ by
       cases s₁ <;> cases s₂ <;> dsimp only at h
       · exact congrArg Sum.inl (by simpa using (flGaussEquiv mDim n).injective h)
       · exact absurd ((flGaussEquiv mDim n).injective h) (by simp)
       · exact absurd ((flGaussEquiv mDim n).injective h) (by simp)
       · exact congrArg Sum.inr (by simpa using (flGaussEquiv mDim n).injective h)⟩
  have heSep_inl (i : Fin mDim) :
      eSep (Sum.inl i) = flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inl i))) := rfl
  have heSep_inr (j : Fin n) :
      eSep (Sum.inr j) = flGaussEquiv mDim n (Sum.inr (Sum.inr (Sum.inr j))) := rfl
  rw [flPsiS_def, abs_one, mul_one, flCascadeM_rsbToFlM]
  congr 1
  refine liftedCascade_separable_unitNorm_eq_parisiVecCascade eSep hx hy (flBasisTable x y)
    (fun i q_idx ↦ flBasisTable_u2 x y i q_idx)
    (fun j q_idx ↦ flBasisTable_h x y j q_idx)
    r β hm p_rsb q_rsb
    (flOuterWeightS mDim n (r + 1) (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb) 0)
    (flInnerSigmaS mDim n (r + 1) (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb) 0)
    (fun i ↦ ?_) (fun j ↦ ?_) (fun α hα ↦ ?_) (fun k i ↦ ?_) (fun k j ↦ ?_) (fun k α hα ↦ ?_)
  · rw [heSep_inl, flOuterWeightS_def, Equiv.symm_apply_apply]
    simp only [sub_zero, Real.sqrt_one, one_mul, flStepB_def, parisiAlphaStep_last]
    have hc : (Fin.last (r + 1) : Fin (r + 2)).castSucc = (Fin.last r).succ.castSucc :=
      Fin.ext (by simp [Fin.last])
    have hs : (Fin.last (r + 1) : Fin (r + 2)).succ = Fin.last (r + 2) :=
      Fin.ext (by simp [Fin.last])
    rw [hc, hs, rsbToFlOverlap_succ_castSucc, rsbToFlOverlap_last, sub_zero]
    have hidx : (⟨r - (Fin.last r).val, by omega⟩ : Fin (r + 1)) = 0 := by ext; simp
    rw [hidx]
  · rw [heSep_inr, flOuterWeightS_def, Equiv.symm_apply_apply]
    simp only [sub_zero, Real.sqrt_one, one_mul, flStepC_def, parisiAlphaStep_last]
    have hc : (Fin.last (r + 1) : Fin (r + 2)).castSucc = (Fin.last r).succ.castSucc :=
      Fin.ext (by simp [Fin.last])
    have hs : (Fin.last (r + 1) : Fin (r + 2)).succ = Fin.last (r + 2) :=
      Fin.ext (by simp [Fin.last])
    rw [hc, hs, rsbToFlOverlap_succ_castSucc, rsbToFlOverlap_last, sub_zero]
    have hidx : (⟨r - (Fin.last r).val, by omega⟩ : Fin (r + 1)) = 0 := by ext; simp
    rw [hidx]
  · simp only [flOuterWeightS_def, Real.sqrt_zero]
    rcases heq : (flGaussEquiv mDim n).symm α with _ | (_ | (i | j))
    · rfl
    · rfl
    · exact absurd ⟨Sum.inl i, (flGaussEquiv mDim n).symm_apply_eq.mp heq ▸ rfl⟩ hα
    · exact absurd ⟨Sum.inr j, (flGaussEquiv mDim n).symm_apply_eq.mp heq ▸ rfl⟩ hα
  · rw [heSep_inl, flInnerSigmaS_def, Equiv.symm_apply_apply]
    simp only [sub_zero, Real.sqrt_one, one_mul, Nat.add_sub_cancel]
    exact flStepB_rsbToFlOverlap_eq r p_rsb k
  · rw [heSep_inr, flInnerSigmaS_def, Equiv.symm_apply_apply]
    simp only [sub_zero, Real.sqrt_one, one_mul, Nat.add_sub_cancel]
    rw [flStepC_def, ← flStepB_def]
    exact flStepB_rsbToFlOverlap_eq r q_rsb k
  · simp only [flInnerSigmaS_def]
    rcases heq : (flGaussEquiv mDim n).symm α with _ | (_ | (i | j))
    · rfl
    · rfl
    · exact absurd ⟨Sum.inl i, (flGaussEquiv mDim n).symm_apply_eq.mp heq ▸ rfl⟩ hα
    · exact absurd ⟨Sum.inr j, (flGaussEquiv mDim n).symm_apply_eq.mp heq ▸ rfl⟩ hα

/-- Exact algebraic trace-core matching identity: under `rsbToFlOverlap` and
`rsbToFlM`, the sfl-RDT overlap-difference sum equals `parisiTraceLimitCore r m_rsb q_rsb p_rsb`. -/
theorem sum_rsbToFl_pq_diff_mul_m_eq_parisiTraceLimitCore (r : ℕ)
    (m_rsb : Fin r → ℝ) (q_rsb p_rsb : Fin (r + 1) → ℝ) :
    (∑ k : Fin (r + 2),
      (rsbToFlOverlap r p_rsb k.castSucc * rsbToFlOverlap r q_rsb k.castSucc -
        rsbToFlOverlap r p_rsb k.succ * rsbToFlOverlap r q_rsb k.succ) *
        rsbToFlM r m_rsb k.succ) =
      parisiTraceLimitCore r m_rsb q_rsb p_rsb := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hk0 : (rsbToFlOverlap r p_rsb (0 : Fin (r + 2)).castSucc *
        rsbToFlOverlap r q_rsb (0 : Fin (r + 2)).castSucc -
      rsbToFlOverlap r p_rsb (0 : Fin (r + 2)).succ *
        rsbToFlOverlap r q_rsb (0 : Fin (r + 2)).succ) *
      rsbToFlM r m_rsb (0 : Fin (r + 2)).succ =
      1 - q_rsb (Fin.last r) * p_rsb (Fin.last r) := by
    have hs : (0 : Fin (r + 2)).succ = (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)).succ.castSucc := rfl
    rw [show (0 : Fin (r + 2)).castSucc = 0 from rfl, hs, rsbToFlOverlap_zero, rsbToFlOverlap_zero,
      rsbToFlOverlap_succ_castSucc, rsbToFlOverlap_succ_castSucc, rsbToFlM_one]
    have hlast : (⟨r - 0, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (by simp [Fin.last])
    rw [hlast]; ring
  have hklast : rsbToFlM r m_rsb (Fin.last r).succ.succ = 0 := by
    rw [show (Fin.last r : Fin (r + 1)).succ.succ = Fin.last (r + 2) from
      Fin.ext (by simp [Fin.last])]
    exact rsbToFlM_last r m_rsb
  rw [hk0, hklast, mul_zero, add_zero, parisiTraceLimitCore_def]
  congr 1
  let eRev : Fin r ≃ Fin r :=
    { toFun := fun i ↦ ⟨r - 1 - i.val, by omega⟩
      invFun := fun k ↦ ⟨r - 1 - k.val, by omega⟩
      left_inv := fun i ↦ Fin.ext (by simp; omega)
      right_inv := fun k ↦ Fin.ext (by simp; omega) }
  have hmid (i : Fin r) :
      (rsbToFlOverlap r p_rsb i.castSucc.succ.castSucc *
          rsbToFlOverlap r q_rsb i.castSucc.succ.castSucc -
        rsbToFlOverlap r p_rsb i.castSucc.succ.succ *
          rsbToFlOverlap r q_rsb i.castSucc.succ.succ) *
        rsbToFlM r m_rsb i.castSucc.succ.succ =
      m_rsb (eRev i) *
        (q_rsb (eRev i).succ * p_rsb (eRev i).succ -
          q_rsb (eRev i).castSucc * p_rsb (eRev i).castSucc) := by
    have h1 : i.castSucc.succ.castSucc = i.castSucc.succ.castSucc := rfl
    have h2 : i.castSucc.succ.succ = i.succ.succ.castSucc := Fin.ext (by simp)
    rw [rsbToFlOverlap_succ_castSucc, rsbToFlOverlap_succ_castSucc, h2,
      rsbToFlOverlap_succ_castSucc, rsbToFlOverlap_succ_castSucc, rsbToFlM_succ_succ_castSucc]
    have he1 : (⟨r - i.castSucc.val, by omega⟩ : Fin (r + 1)) = (eRev i).succ :=
      Fin.ext (by simp [eRev]; omega)
    have he2 : (⟨r - i.succ.val, by omega⟩ : Fin (r + 1)) = (eRev i).castSucc :=
      Fin.ext (by simp [eRev]; omega)
    have he3 : (⟨r - 1 - i.val, by omega⟩ : Fin r) = eRev i := rfl
    rw [he1, he2, he3]; ring
  simp_rw [hmid]
  exact eRev.sum_comp (fun k ↦ m_rsb k * (q_rsb k.succ * p_rsb k.succ -
    q_rsb k.castSucc * p_rsb k.castSucc))

/-- Exact finite-$n$ matching identity: at `(s = 1, t = 0)`, `flPsi1` on
unit-norm families under `rsbToFlOverlap` and `rsbToFlM` equals the expanded $r$-RSB free energy
estimate `parisiFreeEnergyExpandedN r β x y m_rsb q_rsb p_rsb`. -/
theorem flPsi1_zero_rsbToFl_eq_parisiFreeEnergyExpandedN {mDim n l : ℕ} [NeZero l]
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
    (r : ℕ) (β : ℝ) {m_rsb : Fin r → ℝ} (hm : ∀ k : Fin r, 0 < m_rsb k)
    (p_rsb q_rsb : Fin (r + 1) → ℝ) :
    flPsi1 x y (r + 1) (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb)
        (rsbToFlM r m_rsb) β 1 0 =
      parisiFreeEnergyExpandedN r β x y m_rsb q_rsb p_rsb := by
  rw [flPsi1_zero_eq_flPsiS_zero_of_unitNorm hx hy (r + 1) _ _ _ β 1 (rsbToFlM_interior_pos hm),
    sum_rsbToFl_pq_diff_mul_m_eq_parisiTraceLimitCore,
    flPsiS_zero_rsbToFl_eq_parisiVecCascade hx hy r β hm, parisiFreeEnergyExpandedN_def]
  have hpref : -(Real.sign (1 : ℝ) * 1 * β / (2 * √(n : ℝ))) =
      (β * √(n : ℝ))⁻¹ * (-(β ^ 2 / 2)) := by
    rw [Real.sign_one, one_mul, one_mul]
    by_cases hβ : β = 0
    · subst hβ; simp
    by_cases hn : √(n : ℝ) = 0
    · simp [hn]
    field_simp [hβ, hn]
  rw [hpref]; ring

/-- Compact-form finite-$n$ matching identity (`\label{eq:match7}` + Observation 3): under ordered
product overlaps `q_rsb * p_rsb ≤ 1`, `flPsi1` at `(s = 1, t = 0)` equals
`parisiFreeEnergyCompactN r β x y m_rsb q_rsb p_rsb`. -/
theorem flPsi1_zero_rsbToFl_eq_parisiFreeEnergyCompactN {mDim n l : ℕ} [NeZero l]
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
    (r : ℕ) (β : ℝ) {m_rsb : Fin r → ℝ} (hm : ∀ k : Fin r, 0 < m_rsb k)
    {p_rsb q_rsb : Fin (r + 1) → ℝ}
    (htop : q_rsb (Fin.last r) * p_rsb (Fin.last r) ≤ 1)
    (hmono : ∀ k : Fin r, q_rsb k.castSucc * p_rsb k.castSucc ≤ q_rsb k.succ * p_rsb k.succ) :
    flPsi1 x y (r + 1) (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb)
        (rsbToFlM r m_rsb) β 1 0 =
      parisiFreeEnergyCompactN r β x y m_rsb q_rsb p_rsb := by
  rw [flPsi1_zero_rsbToFl_eq_parisiFreeEnergyExpandedN hx hy r β hm,
    obs_rrsb_freeEnergyN_eq r β x y (fun k ↦ (hm k).ne') htop hmono]

/-- Counterexample witnessing the omitted leading minus sign in intermediate Eq.
(`\label{eq:match5}`, `genprovrsb.tex:1837`, repaired in Eq. `\label{eq:match7}`,
`genprovrsb.tex:1851`): on the genuine unit-norm carrier `posConstFamily 1` at `β = 1`, `r = 0`,
`p_rsb = ![0]`, `q_rsb = ![0]`, the `+`-sign expression printed in Eq.
disagrees with `parisiFreeEnergyExpandedN`. -/
theorem eq_match5_printed_sign_counterexample :
    ∃ (x y : Fin (2 ^ 1) → Fin 1 → ℝ),
      IsUnitNormFamily x ∧ IsUnitNormFamily y ∧
      ((1 : ℝ) / (2 * √((1 : ℕ) : ℝ))) *
          (∑ k : Fin (0 + 2),
            (rsbToFlOverlap 0 ![0] k.castSucc * rsbToFlOverlap 0 ![0] k.castSucc -
              rsbToFlOverlap 0 ![0] k.succ * rsbToFlOverlap 0 ![0] k.succ) *
              rsbToFlM 0 ![] k.succ) +
        flPsiS x y 1 (rsbToFlOverlap 0 ![0]) (rsbToFlOverlap 0 ![0]) (rsbToFlM 0 ![]) 1 1 0 ≠
      parisiFreeEnergyExpandedN 0 1 x y ![] ![0] ![0] := by
  have hx : IsUnitNormFamily (posConstFamily 1) :=
    (isPositiveBinaryPerceptronSpecialization_sk_posConst Nat.one_pos).2.isUnitNormFamily
  refine ⟨posConstFamily 1, posConstFamily 1, hx, hx, ?_⟩
  rw [ ← flPsi1_zero_rsbToFl_eq_parisiFreeEnergyExpandedN hx hx 0 1 (fun k ↦ Fin.elim0 k) ![0] ![0],
    flPsi1_zero_eq_flPsiS_zero_of_unitNorm hx hx 1 _ _ _ 1 1
      (rsbToFlM_interior_pos (fun k ↦ Fin.elim0 k)),
    sum_rsbToFl_pq_diff_mul_m_eq_parisiTraceLimitCore, parisiTraceLimitCore_zero]
  simp only [Matrix.cons_val_zero, mul_zero, sub_zero, mul_one, Real.sign_one, Nat.cast_one,
    Real.sqrt_one]
  norm_num

/-! ### 3. Stationarity Transport (`\label{eq:match2}` $\leftrightarrow$ `\label{eq:saip4}`) -/

private lemma rsbToFlOverlap_update (r : ℕ) (p_rsb : Fin (r + 1) → ℝ) (j : Fin (r + 1)) (u : ℝ) :
    rsbToFlOverlap r (Function.update p_rsb j u) =
      Function.update (rsbToFlOverlap r p_rsb)
        (⟨r - j.val, by omega⟩ : Fin (r + 1)).succ.castSucc u := by
  ext idx
  by_cases h : idx = (⟨r - j.val, by omega⟩ : Fin (r + 1)).succ.castSucc
  · subst h
    rw [Function.update_self, rsbToFlOverlap_succ_castSucc,
      show (⟨r - (r - j.val), by omega⟩ : Fin (r + 1)) = j from Fin.ext (by simp; omega),
      Function.update_self]
  · rw [Function.update_of_ne h]
    by_cases h0 : idx.val = 0
    · simp [rsbToFlOverlap_def, h0]
    · by_cases hle : idx.val ≤ r + 1
      · simp only [rsbToFlOverlap_def, h0, hle, ↓reduceDIte]
        have hne : (⟨r + 1 - idx.val, by omega⟩ : Fin (r + 1)) ≠ j := fun heq ↦ h (Fin.ext (by
          have hv : r + 1 - idx.val = j.val := by simpa [Fin.ext_iff] using heq
          simp; omega))
        rw [Function.update_of_ne hne]
      · simp [rsbToFlOverlap_def, h0, hle]

private lemma rsbToFlM_update (r : ℕ) (m_rsb : Fin r → ℝ) (i : Fin r) (u : ℝ) :
    rsbToFlM r (Function.update m_rsb i u) =
      Function.update (rsbToFlM r m_rsb)
        (⟨r - i.val, by omega⟩ : Fin (r + 1)).succ.castSucc u := by
  ext idx
  by_cases h : idx = (⟨r - i.val, by omega⟩ : Fin (r + 1)).succ.castSucc
  · subst h
    have hidx : (⟨r - i.val, by omega⟩ : Fin (r + 1)).succ.castSucc =
        (⟨r - 1 - i.val, by omega⟩ : Fin r).succ.succ.castSucc := Fin.ext (by simp; omega)
    rw [Function.update_self, hidx, rsbToFlM_succ_succ_castSucc,
      show (⟨r - 1 - (r - 1 - i.val), by omega⟩ : Fin r) = i from Fin.ext (by simp; omega),
      Function.update_self]
  · rw [Function.update_of_ne h]
    by_cases h1 : idx.val ≤ 1
    · simp [rsbToFlM_def, h1]
    · by_cases hle : idx.val ≤ r + 1
      · simp only [rsbToFlM_def, h1, hle, ↓reduceDIte]
        have hne : (⟨r + 1 - idx.val, by omega⟩ : Fin r) ≠ i := fun heq ↦ h (Fin.ext (by
          have hv : r + 1 - idx.val = i.val := by simpa [Fin.ext_iff] using heq
          simp; omega))
        rw [Function.update_of_ne hne]
      · simp [rsbToFlM_def, h1, hle]

/-- Equivalence between $\frac{\partial \bar{f}_{\mathrm{sq}, n}^{(r)}}{\partial p_j}$ and
`flPsi1DerivP` at `(s = 1, t = 0)` under strict
overlap ordering around $p_j$. -/
theorem hasDerivAt_parisiFreeEnergyExpandedN_p_eq_flPsi1DerivP {mDim n l : ℕ} [NeZero l]
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
    (r : ℕ) (β : ℝ) {m_rsb : Fin r → ℝ} (hm : ∀ k : Fin r, 0 < m_rsb k)
    (p_rsb q_rsb : Fin (r + 1) → ℝ) (j : Fin (r + 1))
    (hp_lo : rsbToFlOverlap r p_rsb (⟨r - j.val, by omega⟩ : Fin (r + 1)).succ.succ < p_rsb j)
    (hp_hi : p_rsb j <
      rsbToFlOverlap r p_rsb (⟨r - j.val, by omega⟩ : Fin (r + 1)).castSucc.castSucc) :
    HasDerivAt
      (fun u ↦ parisiFreeEnergyExpandedN r β x y m_rsb q_rsb (Function.update p_rsb j u))
      (flPsi1DerivP x y (r + 1) (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb)
        (rsbToFlM r m_rsb) β 1 0 ⟨r - j.val, by omega⟩) (p_rsb j) := by
  let k₁ : Fin (r + 1) := ⟨r - j.val, by omega⟩
  have hpj : rsbToFlOverlap r p_rsb k₁.succ.castSucc = p_rsb j := by
    rw [rsbToFlOverlap_succ_castSucc]; congr 1; exact Fin.ext (by simp [k₁]; omega)
  have hfn : (fun u ↦ parisiFreeEnergyExpandedN r β x y m_rsb q_rsb (Function.update p_rsb j u)) =
      fun u ↦ flPsi1 x y (r + 1) (Function.update (rsbToFlOverlap r p_rsb) k₁.succ.castSucc u)
        (rsbToFlOverlap r q_rsb) (rsbToFlM r m_rsb) β 1 0 := funext fun u ↦ by
    rw [← flPsi1_zero_rsbToFl_eq_parisiFreeEnergyExpandedN hx hy r β hm, rsbToFlOverlap_update]
  rw [hfn, ← hpj]
  exact hasDerivAt_flPsi1_p hx hy (r + 1) (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb)
    (rsbToFlM r m_rsb) β 1 0 (rsbToFlM_zero r m_rsb) (rsbToFlM_last r m_rsb)
    (rsbToFlM_interior_pos hm) ⟨le_rfl, zero_le_one⟩ k₁ (Or.inl rfl) (Or.inl rfl)
    (Or.inr (hpj ▸ hp_lo)) (Or.inr (hpj ▸ hp_hi))

/-- Equivalence between $\frac{\partial \bar{f}_{\mathrm{sq}, n}^{(r)}}{\partial \bar{q}_j}$ and
`flPsi1DerivQ` at `(s = 1, t = 0)` under strict
overlap ordering around $\bar{q}_j$. -/
theorem hasDerivAt_parisiFreeEnergyExpandedN_q_eq_flPsi1DerivQ {mDim n l : ℕ} [NeZero l]
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
    (r : ℕ) (β : ℝ) {m_rsb : Fin r → ℝ} (hm : ∀ k : Fin r, 0 < m_rsb k)
    (p_rsb q_rsb : Fin (r + 1) → ℝ) (j : Fin (r + 1))
    (hq_lo : rsbToFlOverlap r q_rsb (⟨r - j.val, by omega⟩ : Fin (r + 1)).succ.succ < q_rsb j)
    (hq_hi : q_rsb j <
      rsbToFlOverlap r q_rsb (⟨r - j.val, by omega⟩ : Fin (r + 1)).castSucc.castSucc) :
    HasDerivAt
      (fun u ↦ parisiFreeEnergyExpandedN r β x y m_rsb (Function.update q_rsb j u) p_rsb)
      (flPsi1DerivQ x y (r + 1) (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb)
        (rsbToFlM r m_rsb) β 1 0 ⟨r - j.val, by omega⟩) (q_rsb j) := by
  let k₁ : Fin (r + 1) := ⟨r - j.val, by omega⟩
  have hqj : rsbToFlOverlap r q_rsb k₁.succ.castSucc = q_rsb j := by
    rw [rsbToFlOverlap_succ_castSucc]; congr 1; exact Fin.ext (by simp [k₁]; omega)
  have hfn : (fun u ↦ parisiFreeEnergyExpandedN r β x y m_rsb (Function.update q_rsb j u) p_rsb) =
      fun u ↦ flPsi1 x y (r + 1) (rsbToFlOverlap r p_rsb)
        (Function.update (rsbToFlOverlap r q_rsb) k₁.succ.castSucc u)
        (rsbToFlM r m_rsb) β 1 0 := funext fun u ↦ by
    rw [← flPsi1_zero_rsbToFl_eq_parisiFreeEnergyExpandedN hx hy r β hm, rsbToFlOverlap_update]
  rw [hfn, ← hqj]
  exact hasDerivAt_flPsi1_q hx hy (r + 1) (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb)
    (rsbToFlM r m_rsb) β 1 0 (rsbToFlM_zero r m_rsb) (rsbToFlM_last r m_rsb)
    (rsbToFlM_interior_pos hm) ⟨le_rfl, zero_le_one⟩ k₁ (Or.inl rfl) (Or.inl rfl)
    (Or.inr (hqj ▸ hq_lo)) (Or.inr (hqj ▸ hq_hi))

/-- Equivalence between $\frac{\partial \bar{f}_{\mathrm{sq}, n}^{(r)}}{\partial m_i}$ and
`flPsi1DerivM` at `(s = 1, t = 0)`. -/
theorem hasDerivAt_parisiFreeEnergyExpandedN_m_eq_flPsi1DerivM {mDim n l : ℕ} [NeZero l]
    {x : Fin l → Fin n → ℝ} (hx : IsUnitNormFamily x)
    {y : Fin l → Fin mDim → ℝ} (hy : IsUnitNormFamily y)
    (r : ℕ) (β : ℝ) {m_rsb : Fin r → ℝ} (hm : ∀ k : Fin r, 0 < m_rsb k)
    (p_rsb q_rsb : Fin (r + 1) → ℝ) (i : Fin r) :
    HasDerivAt
      (fun u ↦ parisiFreeEnergyExpandedN r β x y (Function.update m_rsb i u) q_rsb p_rsb)
      (flPsi1DerivM x y (r + 1) (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb)
        (rsbToFlM r m_rsb) β 1 0 ⟨r - i.val, by omega⟩) (m_rsb i) := by
  let k₁ : Fin (r + 1) := ⟨r - i.val, by omega⟩
  have hmi : rsbToFlM r m_rsb k₁.succ.castSucc = m_rsb i := by
    have hidx : k₁.succ.castSucc = (⟨r - 1 - i.val, by omega⟩ : Fin r).succ.succ.castSucc :=
      Fin.ext (by simp [k₁]; omega)
    rw [hidx, rsbToFlM_succ_succ_castSucc]; congr 1; exact Fin.ext (by simp; omega)
  have hev : (fun u ↦ parisiFreeEnergyExpandedN r β x y (Function.update m_rsb i u) q_rsb p_rsb)
      =ᶠ[𝓝 (m_rsb i)]
      fun u ↦ flPsi1 x y (r + 1) (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb)
        (Function.update (rsbToFlM r m_rsb) k₁.succ.castSucc u) β 1 0 := by
    filter_upwards [Ioi_mem_nhds (hm i)] with u hu
    have hmu : ∀ k : Fin r, 0 < Function.update m_rsb i u k := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simpa using hu
      · rw [Function.update_of_ne hk]; exact hm k
    rw [← flPsi1_zero_rsbToFl_eq_parisiFreeEnergyExpandedN hx hy r β hmu, rsbToFlM_update]
  rw [← hmi] at hev ⊢
  exact (hasDerivAt_flPsi1_m hx hy (r + 1) (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb)
    (rsbToFlM r m_rsb) β 1 0 (rsbToFlM_interior_pos hm) k₁).congr_of_eventuallyEq hev

/-! ### 4. Theorem 4 and Non-Vacuity -/

/-- **Theorem 4** (`\label{thm:thm7}`, difference-limit form of Eq. `\label{eq:thm7eq1}`): under the
complete sfl-RDT hypotheses of Corollary 1 at $s = 1$ with $t = 0$ endpoint matched to
`(p_rsb, q_rsb, m_rsb)` via Eq.,
$f_{\mathrm{sq}, n}(\beta_n) - \bar{f}_{\mathrm{sq}, n}^{(r)}(\beta_n) \to 0$ as $n \to \infty$. -/
theorem thm4_parisi_matching_tendsto (mSeq lSeq : ℕ → ℕ) [∀ n, NeZero (lSeq n)]
    (r : ℕ) (β : ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ)
    (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    (hx : ∀ᶠ n in atTop, IsUnitNormFamily (x n)) (hy : ∀ᶠ n in atTop, IsUnitNormFamily (y n))
    (hβ_bnd : ∃ C_β, ∀ᶠ n in atTop, |β n| / √(n : ℝ) ≤ C_β)
    {m_rsb : Fin r → ℝ} (hm_rsb : ∀ k : Fin r, 0 < m_rsb k)
    (p_rsb q_rsb : Fin (r + 1) → ℝ)
    {p_t q_t m_t : ℕ → ℝ → Fin (r + 3) → ℝ} {p' q' m' : ℕ → ℝ → Fin (r + 1) → ℝ}
    (hcont : ∀ᶠ n in atTop, ContinuousOn (p_t n) (Icc 0 1) ∧ ContinuousOn (q_t n) (Icc 0 1) ∧
      ContinuousOn (m_t n) (Icc 0 1))
    (hbnd_pin : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      p_t n t 0 = 1 ∧ q_t n t 0 = 1 ∧ m_t n t 0 = 1 ∧
      p_t n t (Fin.last (r + 2)) = 0 ∧ q_t n t (Fin.last (r + 2)) = 0 ∧
      m_t n t (Fin.last (r + 2)) = 0)
    (hm_pos : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k₁ : Fin (r + 1), 0 < m_t n t k₁.succ.castSucc)
    (hderiv : ∀ᶠ n in atTop, ∀ k₁ : Fin (r + 1),
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v ↦ p_t n v k₁.succ.castSucc) (p' n u k₁) u ∧
        HasDerivAt (fun v ↦ q_t n v k₁.succ.castSucc) (q' n u k₁) u ∧
        HasDerivAt (fun v ↦ m_t n v k₁.succ.castSucc) (m' n u k₁) u) ∧
      ContinuousOn (fun u ↦ p' n u k₁) (Ioo 0 1) ∧
      ContinuousOn (fun u ↦ q' n u k₁) (Ioo 0 1) ∧
      ContinuousOn (fun u ↦ m' n u k₁) (Ioo 0 1))
    (hsteps : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k : Fin (r + 2),
      (0 < p_t n t₀ k.castSucc * q_t n t₀ k.castSucc - p_t n t₀ k.succ * q_t n t₀ k.succ ∨
        (fun u ↦ p_t n u k.castSucc * q_t n u k.castSucc -
          p_t n u k.succ * q_t n u k.succ) =ᶠ[𝓝 t₀] 0) ∧
      (0 < p_t n t₀ k.castSucc - p_t n t₀ k.succ ∨
        (fun u ↦ p_t n u k.castSucc - p_t n u k.succ) =ᶠ[𝓝 t₀] 0) ∧
      (0 < q_t n t₀ k.castSucc - q_t n t₀ k.succ ∨
        (fun u ↦ q_t n u k.castSucc - q_t n u k.succ) =ᶠ[𝓝 t₀] 0))
    (hstat : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k₁ : Fin (r + 1),
      flPsi1DerivP (x n) (y n) (r + 1) (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) 1 t₀ k₁ = 0 ∧
      flPsi1DerivQ (x n) (y n) (r + 1) (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) 1 t₀ k₁ = 0 ∧
      flPsi1DerivM (x n) (y n) (r + 1) (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) 1 t₀ k₁ = 0)
    (hm1_lim : ∃ δ_m : ℕ → ℝ, Tendsto δ_m atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      |1 - m_t n t₀ (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)).succ.castSucc| ≤ δ_m n)
    (hov_lim : ∃ δ_ov : ℕ → ℝ, Tendsto δ_ov atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      ∀ k₁ : Fin (r + 1),
        |m_t n t₀ k₁.succ.castSucc - m_t n t₀ k₁.succ.succ| *
          √(flOverlapVarX (x n) (y n) (r + 1) (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) 1 t₀
            k₁.succ) *
          √(flOverlapVarY (x n) (y n) (r + 1) (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) 1 t₀
            k₁.succ) ≤ δ_ov n)
    (hpq1 : ∀ᶠ n in atTop, ∀ k : Fin (r + 2),
      p_t n 1 k.succ * q_t n 1 k.succ ≤ p_t n 1 k.castSucc * q_t n 1 k.castSucc)
    (hmatch0 : ∀ᶠ n in atTop, p_t n 0 = rsbToFlOverlap r p_rsb ∧
      q_t n 0 = rsbToFlOverlap r q_rsb ∧ m_t n 0 = rsbToFlM r m_rsb) :
    Tendsto (fun n ↦ bilinearFreeEnergyN (β n) (x n) (y n) -
      parisiFreeEnergyExpandedN r (β n) (x n) (y n) m_rsb q_rsb p_rsb) atTop (𝓝 0) := by
  have hcor := cor1_unitNorm_flPsiS_tendsto mSeq lSeq (Nat.succ_pos r) β 1 x y hx hy hβ_bnd
    hcont hbnd_pin hm_pos hderiv hsteps hstat hm1_lim hov_lim hpq1
  refine hcor.congr' ?_
  filter_upwards [hx, hy, hm_pos, hmatch0] with n hxn hyn hmp hm0
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [flPsiS_one_eq_bilinearFreeEnergyN (x n) (y n) (r + 1) _ _ _ (β n) (hmp 1 h1),
    hm0.1, hm0.2.1, hm0.2.2,
    ← flPsi1_zero_eq_flPsiS_zero_of_unitNorm hxn hyn (r + 1) _ _ _ (β n) 1
      (rsbToFlM_interior_pos hm_rsb),
    flPsi1_zero_rsbToFl_eq_parisiFreeEnergyExpandedN hxn hyn r (β n) hm_rsb]

/-- **Theorem 4** (`\label{thm:thm7}`, `limUnder atTop` form of Eq. `\label{eq:thm7eq1}`):
$f_{\mathrm{sq}}(\beta) = \bar{f}_{\mathrm{sq}}^{(r)}(\beta) = \lim_{n \to \infty}
\psi_1(\mathcal{X}_n, \mathcal{Y}_n, \bar{\mathbf{p}}(0), \bar{\mathbf{q}}(0),
\bar{\mathbf{m}}(0), \beta_n, 1, 0)$ for both the expanded and compact $r$-RSB Parisi
functionals. -/
theorem thm4_parisi_matching_freeEnergy_eq (mSeq lSeq : ℕ → ℕ) [∀ n, NeZero (lSeq n)]
    (r : ℕ) (β : ℕ → ℝ)
    (x : (n : ℕ) → Fin (lSeq n) → Fin n → ℝ)
    (y : (n : ℕ) → Fin (lSeq n) → Fin (mSeq n) → ℝ)
    (hx : ∀ᶠ n in atTop, IsUnitNormFamily (x n)) (hy : ∀ᶠ n in atTop, IsUnitNormFamily (y n))
    (hβ_bnd : ∃ C_β, ∀ᶠ n in atTop, |β n| / √(n : ℝ) ≤ C_β)
    {m_rsb : Fin r → ℝ} (hm_rsb : ∀ k : Fin r, 0 < m_rsb k)
    {p_rsb q_rsb : Fin (r + 1) → ℝ}
    (htop : q_rsb (Fin.last r) * p_rsb (Fin.last r) ≤ 1)
    (hmono : ∀ k : Fin r, q_rsb k.castSucc * p_rsb k.castSucc ≤ q_rsb k.succ * p_rsb k.succ)
    {p_t q_t m_t : ℕ → ℝ → Fin (r + 3) → ℝ} {p' q' m' : ℕ → ℝ → Fin (r + 1) → ℝ}
    (hcont : ∀ᶠ n in atTop, ContinuousOn (p_t n) (Icc 0 1) ∧ ContinuousOn (q_t n) (Icc 0 1) ∧
      ContinuousOn (m_t n) (Icc 0 1))
    (hbnd_pin : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      p_t n t 0 = 1 ∧ q_t n t 0 = 1 ∧ m_t n t 0 = 1 ∧
      p_t n t (Fin.last (r + 2)) = 0 ∧ q_t n t (Fin.last (r + 2)) = 0 ∧
      m_t n t (Fin.last (r + 2)) = 0)
    (hm_pos : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k₁ : Fin (r + 1), 0 < m_t n t k₁.succ.castSucc)
    (hderiv : ∀ᶠ n in atTop, ∀ k₁ : Fin (r + 1),
      (∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v ↦ p_t n v k₁.succ.castSucc) (p' n u k₁) u ∧
        HasDerivAt (fun v ↦ q_t n v k₁.succ.castSucc) (q' n u k₁) u ∧
        HasDerivAt (fun v ↦ m_t n v k₁.succ.castSucc) (m' n u k₁) u) ∧
      ContinuousOn (fun u ↦ p' n u k₁) (Ioo 0 1) ∧
      ContinuousOn (fun u ↦ q' n u k₁) (Ioo 0 1) ∧
      ContinuousOn (fun u ↦ m' n u k₁) (Ioo 0 1))
    (hsteps : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k : Fin (r + 2),
      (0 < p_t n t₀ k.castSucc * q_t n t₀ k.castSucc - p_t n t₀ k.succ * q_t n t₀ k.succ ∨
        (fun u ↦ p_t n u k.castSucc * q_t n u k.castSucc -
          p_t n u k.succ * q_t n u k.succ) =ᶠ[𝓝 t₀] 0) ∧
      (0 < p_t n t₀ k.castSucc - p_t n t₀ k.succ ∨
        (fun u ↦ p_t n u k.castSucc - p_t n u k.succ) =ᶠ[𝓝 t₀] 0) ∧
      (0 < q_t n t₀ k.castSucc - q_t n t₀ k.succ ∨
        (fun u ↦ q_t n u k.castSucc - q_t n u k.succ) =ᶠ[𝓝 t₀] 0))
    (hstat : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k₁ : Fin (r + 1),
      flPsi1DerivP (x n) (y n) (r + 1) (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) 1 t₀ k₁ = 0 ∧
      flPsi1DerivQ (x n) (y n) (r + 1) (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) 1 t₀ k₁ = 0 ∧
      flPsi1DerivM (x n) (y n) (r + 1) (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) 1 t₀ k₁ = 0)
    (hm1_lim : ∃ δ_m : ℕ → ℝ, Tendsto δ_m atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      |1 - m_t n t₀ (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)).succ.castSucc| ≤ δ_m n)
    (hov_lim : ∃ δ_ov : ℕ → ℝ, Tendsto δ_ov atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      ∀ k₁ : Fin (r + 1),
        |m_t n t₀ k₁.succ.castSucc - m_t n t₀ k₁.succ.succ| *
          √(flOverlapVarX (x n) (y n) (r + 1) (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) 1 t₀
            k₁.succ) *
          √(flOverlapVarY (x n) (y n) (r + 1) (p_t n t₀) (q_t n t₀) (m_t n t₀) (β n) 1 t₀
            k₁.succ) ≤ δ_ov n)
    (hpq1 : ∀ᶠ n in atTop, ∀ k : Fin (r + 2),
      p_t n 1 k.succ * q_t n 1 k.succ ≤ p_t n 1 k.castSucc * q_t n 1 k.castSucc)
    (hmatch0 : ∀ᶠ n in atTop, p_t n 0 = rsbToFlOverlap r p_rsb ∧
      q_t n 0 = rsbToFlOverlap r q_rsb ∧ m_t n 0 = rsbToFlM r m_rsb)
    {L : ℝ} (hL : Tendsto
      (fun n ↦ parisiFreeEnergyExpandedN r (β n) (x n) (y n) m_rsb q_rsb p_rsb) atTop (𝓝 L)) :
    bilinearFreeEnergy mSeq lSeq β x y =
        parisiFreeEnergyExpanded mSeq lSeq r β x y m_rsb q_rsb p_rsb ∧
      parisiFreeEnergyExpanded mSeq lSeq r β x y m_rsb q_rsb p_rsb =
        parisiFreeEnergyCompact mSeq lSeq r β x y m_rsb q_rsb p_rsb ∧
      parisiFreeEnergyCompact mSeq lSeq r β x y m_rsb q_rsb p_rsb =
        limUnder atTop (fun n ↦ flPsi1 (x n) (y n) (r + 1)
          (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb) (rsbToFlM r m_rsb) (β n) 1 0) := by
  have hdiff := thm4_parisi_matching_tendsto mSeq lSeq r β x y hx hy hβ_bnd hm_rsb p_rsb q_rsb
    hcont hbnd_pin hm_pos hderiv hsteps hstat hm1_lim hov_lim hpq1 hmatch0
  have hbf : Tendsto (fun n ↦ bilinearFreeEnergyN (β n) (x n) (y n)) atTop (𝓝 L) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add hL
  have hpsi1 : Tendsto (fun n ↦ flPsi1 (x n) (y n) (r + 1)
      (rsbToFlOverlap r p_rsb) (rsbToFlOverlap r q_rsb) (rsbToFlM r m_rsb) (β n) 1 0)
      atTop (𝓝 L) :=
    hL.congr' (by
      filter_upwards [hx, hy] with n hxn hyn
      exact (flPsi1_zero_rsbToFl_eq_parisiFreeEnergyExpandedN
        hxn hyn r (β n) hm_rsb p_rsb q_rsb).symm)
  have hobs := obs_rrsb_freeEnergy_eq mSeq lSeq r β x y (fun k ↦ (hm_rsb k).ne') htop hmono
  rw [bilinearFreeEnergy_def, hbf.limUnder_eq, parisiFreeEnergyExpanded_def, hL.limUnder_eq,
    ← hobs, parisiFreeEnergyExpanded_def, hL.limUnder_eq, hpsi1.limUnder_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- Concrete end-to-end non-vacuity instantiation of Theorem 3, Corollary 1, and Theorem 4 on the
genuine sphere carrier `posConstFamily` at `β n = βBar * √n` (`0 < βBar`), proving that ALL
hypotheses of `thm4_parisi_matching_freeEnergy_eq` hold jointly without vacuity and yield
`bilinearFreeEnergy = parisiFreeEnergyExpanded = parisiFreeEnergyCompact = (2 * log 2) / βBar`. -/
theorem thm4_nonvacuity_posConstFamily {βBar : ℝ} (hβ : 0 < βBar) :
    let p_t : ℕ → ℝ → Fin 3 → ℝ := fun _ _ ↦ rsbToFlOverlap 0 ![1]
    let m_t : ℕ → ℝ → Fin 3 → ℝ := fun _ _ ↦ rsbToFlM 0 ![]
    (∀ᶠ n in atTop, IsUnitNormFamily (posConstFamily n)) ∧
    (∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k₁ : Fin 1,
      flPsi1DerivP (posConstFamily n) (posConstFamily n) 1 (p_t n t₀) (p_t n t₀) (m_t n t₀)
        (βBar * √(n : ℝ)) 1 t₀ k₁ = 0 ∧
      flPsi1DerivQ (posConstFamily n) (posConstFamily n) 1 (p_t n t₀) (p_t n t₀) (m_t n t₀)
        (βBar * √(n : ℝ)) 1 t₀ k₁ = 0 ∧
      flPsi1DerivM (posConstFamily n) (posConstFamily n) 1 (p_t n t₀) (p_t n t₀) (m_t n t₀)
        (βBar * √(n : ℝ)) 1 t₀ k₁ = 0) ∧
    bilinearFreeEnergy id (fun n ↦ 2 ^ n) (fun n ↦ βBar * √(n : ℝ))
        posConstFamily posConstFamily = (2 * Real.log 2) / βBar ∧
    parisiFreeEnergyCompact id (fun n ↦ 2 ^ n) 0 (fun n ↦ βBar * √(n : ℝ))
        posConstFamily posConstFamily ![] ![1] ![1] = (2 * Real.log 2) / βBar := by
  intro p_t m_t
  have hx_unit : ∀ {n : ℕ}, 0 < n → IsUnitNormFamily (posConstFamily n) := fun hn ↦
    (isPositiveBinaryPerceptronSpecialization_sk_posConst hn).2.isUnitNormFamily
  have hx_ev : ∀ᶠ n in atTop, IsUnitNormFamily (posConstFamily n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn; exact hx_unit hn
  have hvecDot_one : ∀ {n : ℕ}, 0 < n → ∀ (i₁ i₂ : Fin (2 ^ n)),
      vecDot (posConstFamily n i₁) (posConstFamily n i₂) = 1 := fun {n} hn i₁ i₂ ↦ by
    have heq : posConstFamily n i₁ = posConstFamily n i₂ := by ext; simp
    rw [heq, vecDot_self_eq_vecNormSq, isUnitNormVec_iff_vecNormSq.mp (hx_unit hn i₂)]
  have hp_eq : rsbToFlOverlap 0 ![1] = ![1, 1, 0] := by
    ext j; fin_cases j <;> simp [rsbToFlOverlap_def]
  have hm_eq : rsbToFlM 0 ![] = ![1, 1, 0] := by
    ext j; fin_cases j <;> simp [rsbToFlM_def]
  have hstat_ev : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k₁ : Fin 1,
      flPsi1DerivP (posConstFamily n) (posConstFamily n) 1 (p_t n t₀) (p_t n t₀) (m_t n t₀)
        (βBar * √(n : ℝ)) 1 t₀ k₁ = 0 ∧
      flPsi1DerivQ (posConstFamily n) (posConstFamily n) 1 (p_t n t₀) (p_t n t₀) (m_t n t₀)
        (βBar * √(n : ℝ)) 1 t₀ k₁ = 0 ∧
      flPsi1DerivM (posConstFamily n) (posConstFamily n) 1 (p_t n t₀) (p_t n t₀) (m_t n t₀)
        (βBar * √(n : ℝ)) 1 t₀ k₁ = 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn t₀ _ k₁
    fin_cases k₁
    have h0_obs : (fun q₁ q₂ : Fin (2 ^ n) × Fin (2 ^ n) ↦
        vecNorm (posConstFamily n q₁.1) * vecNorm (posConstFamily n q₂.1) *
          (rsbToFlOverlap 0 ![1] (0 : Fin 1).succ.castSucc *
            vecNorm (posConstFamily n q₁.2) * vecNorm (posConstFamily n q₂.2) -
            vecDot (posConstFamily n q₂.2) (posConstFamily n q₁.2))) =
        fun _ _ ↦ 0 := by
      ext q₁ q₂
      rw [hp_eq, isUnitNormVec_iff.mp (hx_unit hn _), isUnitNormVec_iff.mp (hx_unit hn _),
        isUnitNormVec_iff.mp (hx_unit hn _), isUnitNormVec_iff.mp (hx_unit hn _),
        hvecDot_one hn]
      simp
    have h0_obsQ : (fun q₁ q₂ : Fin (2 ^ n) × Fin (2 ^ n) ↦
        vecNorm (posConstFamily n q₁.2) * vecNorm (posConstFamily n q₂.2) *
          (rsbToFlOverlap 0 ![1] (0 : Fin 1).succ.castSucc *
            vecNorm (posConstFamily n q₁.1) * vecNorm (posConstFamily n q₂.1) -
            vecDot (posConstFamily n q₂.1) (posConstFamily n q₁.1))) =
        fun _ _ ↦ 0 := by
      ext q₁ q₂
      rw [hp_eq, isUnitNormVec_iff.mp (hx_unit hn _), isUnitNormVec_iff.mp (hx_unit hn _),
        isUnitNormVec_iff.mp (hx_unit hn _), isUnitNormVec_iff.mp (hx_unit hn _),
        hvecDot_one hn]
      simp
    have hP0 : flPsi1DerivP (posConstFamily n) (posConstFamily n) 1 (p_t n t₀) (p_t n t₀)
        (m_t n t₀) (βBar * √(n : ℝ)) 1 t₀ 0 = 0 := by
      dsimp only [p_t, m_t]
      rw [flPsi1DerivP_def, h0_obs, flGammaLevelExpect_const _ _ _ _ _ _ _ _ _ _
        (rsbToFlM_interior_pos (fun k ↦ Fin.elim0 k)), mul_zero]
    have hQ0 : flPsi1DerivQ (posConstFamily n) (posConstFamily n) 1 (p_t n t₀) (p_t n t₀)
        (m_t n t₀) (βBar * √(n : ℝ)) 1 t₀ 0 = 0 := by
      dsimp only [p_t, m_t]
      rw [flPsi1DerivQ_def, h0_obsQ, flGammaLevelExpect_const _ _ _ _ _ _ _ _ _ _
        (rsbToFlM_interior_pos (fun k ↦ Fin.elim0 k)), mul_zero]
    have hM0 : flPsi1DerivM (posConstFamily n) (posConstFamily n) 1 (p_t n t₀) (p_t n t₀)
        (m_t n t₀) (βBar * √(n : ℝ)) 1 t₀ 0 = 0 := by
      dsimp only [p_t, m_t]
      have hnp : flNormProd (posConstFamily n) (posConstFamily n) = fun _ _ ↦ 1 := by
        ext q₁ q₂; simp [flNormProd_def, isUnitNormVec_iff.mp (hx_unit hn _)]
      have hσ0 : flInnerSigma n n 1 (rsbToFlOverlap 0 ![1]) (rsbToFlOverlap 0 ![1]) t₀ =
          fun _ _ ↦ 0 := by
        ext i α; fin_cases i
        simp only [flInnerSigma_def, hp_eq, flStepA_def, flStepB_def, flStepC_def]
        rcases (flGaussEquiv n n).symm α with _ | (_ | (_ | _)) <;> simp
      have hm_c : flCascadeM 1 (rsbToFlM 0 ![]) = ![1] := by
        ext i; fin_cases i; simp [flCascadeM_def, hm_eq]
      have hlmd : ∀ z, liftedMDerivTerm (flGaussDim n n) (2 ^ n) (βBar * √(n : ℝ)) 1
          (flBasisTable (posConstFamily n) (posConstFamily n)) 1 ![1] (fun _ _ ↦ 0)
          (fun q_idx ↦ cascadeShift (flBasisTable (posConstFamily n) (posConstFamily n))
            (flOuterWeight n n 1 (rsbToFlOverlap 0 ![1]) (rsbToFlOverlap 0 ![1]) t₀) z q_idx)
          0 = 0 := fun z ↦ by
        set D_z : Fin (2 ^ n) × Fin (2 ^ n) → ℝ := fun q_idx ↦
          cascadeShift (flBasisTable (posConstFamily n) (posConstFamily n))
            (flOuterWeight n n 1 (rsbToFlOverlap 0 ![1]) (rsbToFlOverlap 0 ![1]) t₀) z q_idx
        rw [liftedMDerivTerm_succ, Fin.cases_zero]
        dsimp only
        have hsh : ∀ w, (fun q_idx ↦ D_z q_idx +
            cascadeShift (flBasisTable (posConstFamily n) (posConstFamily n))
              (fun _ ↦ (0 : ℝ)) w q_idx) = D_z := fun w ↦ by
          ext q_idx; simp [cascadeShift_def]
        have hcas1 : liftedCascade (flGaussDim n n) (2 ^ n) (βBar * √(n : ℝ)) 1
            (flBasisTable (posConstFamily n) (posConstFamily n)) 1 ![1] (fun _ _ ↦ 0) D_z =
            liftedLogZ (βBar * √(n : ℝ)) 1 D_z :=
          liftedCascade_zero_weights _ _ _ (fun i ↦ by fin_cases i; exact zero_lt_one) D_z
        simp only [hsh, liftedCascade_zero, hcas1, Matrix.cons_val_zero, one_mul, inv_one,
          integral_const, probReal_univ, one_smul]
        rw [mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
        ring
      rw [flPsi1DerivM_def, hnp,
        flGammaLevelExpectExt_const _ _ _ _ _ _ _ _ _ _
          (rsbToFlM_interior_pos (fun k ↦ Fin.elim0 k)),
        flGammaLevelExpectExt_const _ _ _ _ _ _ _ _ _ _
          (rsbToFlM_interior_pos (fun k ↦ Fin.elim0 k)),
        flPsiMDeriv_def, hσ0, hm_c]
      simp_rw [show (⟨1 - 1 - (0 : Fin 1).val, by omega⟩ : Fin 1) = 0 from rfl, hlmd]
      rw [hp_eq]
      simp
    exact ⟨hP0, hQ0, hM0⟩
  have hβ_bnd : ∃ C_β, ∀ᶠ n : ℕ in atTop, |βBar * √(n : ℝ)| / √(n : ℝ) ≤ C_β := by
    refine ⟨βBar, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    rw [abs_mul, abs_of_pos hβ, abs_of_pos hsq_pos, mul_div_cancel_right₀ _ hsq_pos.ne']
  have hov_ev : ∀ᶠ n in atTop, ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ k₁ : Fin 1,
      |m_t n t₀ k₁.succ.castSucc - m_t n t₀ k₁.succ.succ| *
        √(flOverlapVarX (posConstFamily n) (posConstFamily n) 1 (p_t n t₀) (p_t n t₀)
          (m_t n t₀) (βBar * √(n : ℝ)) 1 t₀ k₁.succ) *
        √(flOverlapVarY (posConstFamily n) (posConstFamily n) 1 (p_t n t₀) (p_t n t₀)
          (m_t n t₀) (βBar * √(n : ℝ)) 1 t₀ k₁.succ) ≤ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn t₀ _ k₁
    fin_cases k₁
    have hvar0 : flOverlapVarX (posConstFamily n) (posConstFamily n) 1 (p_t n t₀) (p_t n t₀)
        (m_t n t₀) (βBar * √(n : ℝ)) 1 t₀ 1 = 0 := by
      dsimp only [p_t, m_t]
      have hsq0 : (fun q₁ q₂ : Fin (2 ^ n) × Fin (2 ^ n) ↦
          (rsbToFlOverlap 0 ![1] (1 : Fin 2).castSucc * vecNorm (posConstFamily n q₁.1) *
            vecNorm (posConstFamily n q₂.1) -
            vecDot (posConstFamily n q₂.1) (posConstFamily n q₁.1)) ^ 2) = fun _ _ ↦ 0 := by
        ext q₁ q₂
        rw [hp_eq, isUnitNormVec_iff.mp (hx_unit hn _), isUnitNormVec_iff.mp (hx_unit hn _),
          hvecDot_one hn]; simp
      rw [flOverlapVarX_def, hsq0, flGammaLevelExpect_const _ _ _ _ _ _ _ _ _ _
        (rsbToFlM_interior_pos (fun k ↦ Fin.elim0 k))]
    change |m_t n t₀ 1 - m_t n t₀ 2| * √(flOverlapVarX _ _ _ _ _ _ _ _ _ 1) * _ ≤ 0
    rw [hvar0, Real.sqrt_zero, mul_zero, zero_mul]
  have hparisi_ev : (fun n : ℕ ↦ parisiFreeEnergyExpandedN 0 (βBar * √(n : ℝ))
      (posConstFamily n) (posConstFamily n) ![] ![1] ![1]) =ᶠ[atTop]
      fun _ ↦ (2 * Real.log 2) / βBar := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [parisiFreeEnergyExpandedN_def, parisiTraceLimitCore_zero,
      parisiVecCascade_posConstFamily_zero hn βBar le_rfl]
    simp only [Matrix.cons_val_zero, mul_one, sub_self, mul_zero, zero_div, zero_add]
    rw [mul_assoc βBar (√(n : ℝ)) (√(n : ℝ)), Real.mul_self_sqrt hn_pos.le]
    field_simp [hβ.ne', hn_pos.ne']; ring
  have hL : Tendsto (fun n : ℕ ↦ parisiFreeEnergyExpandedN 0 (βBar * √(n : ℝ))
      (posConstFamily n) (posConstFamily n) ![] ![1] ![1])
      atTop (𝓝 ((2 * Real.log 2) / βBar)) :=
    tendsto_const_nhds.congr' hparisi_ev.symm
  have hthm4 := thm4_parisi_matching_freeEnergy_eq id (fun n ↦ 2 ^ n) 0
    (fun n ↦ βBar * √(n : ℝ)) posConstFamily posConstFamily hx_ev hx_ev hβ_bnd
    (fun k ↦ Fin.elim0 k) (by simp [Fin.last]) (fun k ↦ Fin.elim0 k)
    (p_t := p_t) (q_t := p_t) (m_t := m_t)
    (p' := fun _ _ _ ↦ 0) (q' := fun _ _ _ ↦ 0) (m' := fun _ _ _ ↦ 0)
    (Eventually.of_forall fun _ ↦ ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩)
    (Eventually.of_forall fun _ _ _ ↦ by simp [p_t, m_t, hp_eq, hm_eq, Fin.last])
    (Eventually.of_forall fun _ _ _ k₁ ↦ rsbToFlM_interior_pos (fun k ↦ Fin.elim0 k) k₁)
    (Eventually.of_forall fun _ _ ↦ ⟨fun u _ ↦
      ⟨hasDerivAt_const u _, hasDerivAt_const u _, hasDerivAt_const u _⟩,
      continuousOn_const, continuousOn_const, continuousOn_const⟩)
    (Eventually.of_forall fun _ _ _ k ↦ by
      dsimp only [p_t]; rw [hp_eq]
      fin_cases k
      · refine ⟨Or.inr ?_, Or.inr ?_, Or.inr ?_⟩ <;> exact Eventually.of_forall fun _ ↦ by simp
      · refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;> norm_num)
    hstat_ev
    ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun _ _ _ ↦ by simp [m_t, hm_eq]⟩
    ⟨fun _ ↦ 0, tendsto_const_nhds, hov_ev⟩
    (Eventually.of_forall fun _ k ↦ by dsimp only [p_t]; rw [hp_eq]; fin_cases k <;> norm_num)
    (Eventually.of_forall fun _ ↦ ⟨rfl, rfl, rfl⟩)
    hL
  have hexp_eq : parisiFreeEnergyExpanded id (fun n ↦ 2 ^ n) 0 (fun n ↦ βBar * √(n : ℝ))
      posConstFamily posConstFamily ![] ![1] ![1] = (2 * Real.log 2) / βBar := by
    rw [parisiFreeEnergyExpanded_def, hL.limUnder_eq]
  exact ⟨hx_ev, hstat_ev, hthm4.1.trans hexp_eq, hthm4.2.1.symm.trans hexp_eq⟩

end Papers.arxiv_2311_18106
