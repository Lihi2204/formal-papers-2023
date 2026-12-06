module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiichi Morikuni, Koya Sakakibara, Asuka
   Takatsu, "Error estimate for regularized optimal transport problems via Bregman divergence",
   arXiv:2309.11666, https://arxiv.org/abs/2309.11666. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11666.DeformedGenerators
public import Papers.arxiv_2309_11666.ErrorEstimate

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Model Kullback–Leibler Case, Shannon Entropy Identities, and Weed's Theorem 5 Specialization

This module formalizes under standard Lean axioms the remaining Subsection 5.1 specializations for
the model Kullback–Leibler generator $U_o$ of Morikuni, Sakakibara, and Takatsu
(`arXiv:2309.11666`, `main.tex` lines 279–321 and 1448–1492):

* `Papers.arxiv_2309_11666.shannonEntropy` and `Papers.arxiv_2309_11666.shannonEntropyPlan`:
  discrete Shannon entropy $S(z) = -\sum_k z_k \log z_k$ and $S(\Pi) = -\sum_{i,j} \Pi_{ij}
  \log \Pi_{ij}$.
* `Papers.arxiv_2309_11666.vecBregmanReal_klUnitGen` and
  `Papers.arxiv_2309_11666.planBregmanReal_klUnitGen_eq_shannonEntropy`: explicit KL form
  $D_{U_o}(z, w) = \sum_k z_k (\log z_k - \log w_k)$ and the Shannon entropy identity
  $D_{U_o}(\Pi, x \otimes y) = -S(\Pi) + S(x) + S(y)$ for $\Pi \in \Pi(x, y)$.
* `Papers.arxiv_2309_11666.bregmanRadius_klUnitGen_eq_shannonEntropy`: Weed's entropic radius
  $\sup_{\Pi, \Pi' \in \Pi(x, y)} (S(\Pi) - S(\Pi')) = \mathfrak{D}_{U_o}(x, y)$.
* `Papers.arxiv_2309_11666.radiusParam_klUnitGen`,
  `Papers.arxiv_2309_11666.curvatureBound_klUnitGen`,
  `Papers.arxiv_2309_11666.regAdmissibleInterval_klUnitGen`, and
  `Papers.arxiv_2309_11666.regTransport_error_le_klUnitGen`: closed-form specialization of
  Theorem 1.7 to $U = U_o$, recovering Weed's Theorem 5 bound (eq. (5.1)) on the simplified
  interval $(0, \Delta_C(x, y) / (1 + \mathfrak{D}_{U_o}(x, y))]$.
-/

public section

open Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2309_11666

/-- Discrete Shannon entropy $S(z) := -\sum_k z_k \log z_k$ (with $0 \log 0 = 0$). -/
@[expose] noncomputable def shannonEntropy {K : ℕ} (z : Fin K → ℝ) : ℝ :=
  -∑ k, z k * Real.log (z k)

/-- Unfolding equation for `shannonEntropy`. -/
theorem shannonEntropy_def {K : ℕ} (z : Fin K → ℝ) :
    shannonEntropy z = -∑ k, z k * Real.log (z k) := rfl

/-- Discrete Shannon entropy of a transport plan
$S(\Pi) := -\sum_{i, j} \Pi_{ij} \log \Pi_{ij}$. -/
@[expose] noncomputable def shannonEntropyPlan {I J : ℕ} (P : Matrix (Fin I) (Fin J) ℝ) : ℝ :=
  -∑ i, ∑ j, P i j * Real.log (P i j)

/-- Unfolding equation for `shannonEntropyPlan`. -/
theorem shannonEntropyPlan_def {I J : ℕ} (P : Matrix (Fin I) (Fin J) ℝ) :
    shannonEntropyPlan P = -∑ i, ∑ j, P i j * Real.log (P i j) := rfl

/-- For probability vectors $z, w \in \mathcal{P}_K$ with $\mathrm{spt}(z) \subseteq
\mathrm{spt}(w)$, the real-valued $U_o$-Bregman divergence equals the Kullback–Leibler
divergence $\sum_k z_k (\log z_k - \log w_k)$. -/
theorem vecBregmanReal_klUnitGen {K : ℕ} {z w : Fin K → ℝ}
    (hz : z ∈ probSimplex K) (hw : w ∈ probSimplex K) (hsupp : ∀ k, w k = 0 → z k = 0) :
    vecBregmanReal klUnitGen z w = ∑ k, z k * (Real.log (z k) - Real.log (w k)) := by
  have hterm : ∀ k : Fin K,
      (if w k = 0 then 0 else scalarBregmanReal klUnitGen (z k) (w k)) =
        z k * (Real.log (z k) - Real.log (w k)) - (z k - w k) := fun k ↦ by
    by_cases hwk : w k = 0
    · simp [hwk, hsupp k hwk]
    · have hwk_mem : w k ∈ Ioc 0 1 :=
        ⟨lt_of_le_of_ne (hw.1 k) (Ne.symm hwk), le_one_of_mem_probSimplex hw k⟩
      rcases eq_or_lt_of_le (hz.1 k) with hzk | hzk
      · simp [hwk, ← hzk, scalarBregmanReal_klUnitGen_zero_left hwk_mem]
      · simp [hwk, scalarBregmanReal_klUnitGen_of_pos hzk hwk_mem]
  simp only [vecBregmanReal_def, hterm, Finset.sum_sub_distrib, hz.2, hw.2, sub_self, sub_zero]

/-- Shannon entropy identity for any feasible transport plan $\Pi \in \Pi(x, y)$:
$D_{U_o}(\Pi, x \otimes y) = -S(\Pi) + S(x) + S(y)$. -/
theorem planBregmanReal_klUnitGen_eq_shannonEntropy {I J : ℕ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y) :
    planBregmanReal klUnitGen P (prodPlan x y) =
      -shannonEntropyPlan P + shannonEntropy x + shannonEntropy y := by
  have hterm : ∀ i j,
      (if prodPlan x y i j = 0 then 0 else scalarBregmanReal klUnitGen (P i j) (prodPlan x y i j)) =
        P i j * (Real.log (P i j) - Real.log (x i) - Real.log (y j)) - (P i j - x i * y j) := by
    intro i j
    by_cases hxy : prodPlan x y i j = 0
    · have hPij : P i j = 0 := eq_zero_of_prodPlan_eq_zero hP hxy
      have hxy' : x i * y j = 0 := by simpa [prodPlan_apply] using hxy
      simp [hPij, hxy']
    · have hx_pos : 0 < x i := lt_of_le_of_ne (hx.1 i) fun h ↦ hxy (by simp [prodPlan_apply, ← h])
      have hy_pos : 0 < y j := lt_of_le_of_ne (hy.1 j) fun h ↦ hxy (by simp [prodPlan_apply, ← h])
      have hxy_mem : prodPlan x y i j ∈ Ioc 0 1 := by
        refine ⟨lt_of_le_of_ne (mul_nonneg (hx.1 i) (hy.1 j)) (Ne.symm hxy), ?_⟩
        rw [prodPlan_apply]
        calc x i * y j ≤ 1 * y j := mul_le_mul_of_nonneg_right (le_one_of_mem_probSimplex hx i)
              (hy.1 j)
          _ ≤ 1 := by rw [one_mul]; exact le_one_of_mem_probSimplex hy j
      have hsub : scalarBregmanReal klUnitGen (P i j) (prodPlan x y i j) =
          P i j * (Real.log (P i j) - Real.log (prodPlan x y i j)) - (P i j - x i * y j) := by
        rcases eq_or_lt_of_le (hP.1 i j) with hPij | hPij
        · rw [← hPij, scalarBregmanReal_klUnitGen_zero_left hxy_mem, prodPlan_apply]; ring
        · rw [scalarBregmanReal_klUnitGen_of_pos hPij hxy_mem, prodPlan_apply]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy), hsub, prodPlan_apply,
        Real.log_mul hx_pos.ne' hy_pos.ne']
      ring
  have hsumP : ∑ i, ∑ j, P i j = 1 := sum_sum_eq_one_of_mem_transportPlans hx hP
  have hsumXY : ∑ i, ∑ j, x i * y j = 1 := by
    simp only [← Finset.mul_sum, hy.2, mul_one, hx.2]
  have hrow : ∑ i, ∑ j, P i j * Real.log (x i) = ∑ i, x i * Real.log (x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hP.2.1 i]
  have hcol : ∑ i, ∑ j, P i j * Real.log (y j) = ∑ j, y j * Real.log (y j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, hP.2.2 j]
  simp only [planBregmanReal_def, hterm, Finset.sum_sub_distrib, mul_sub, hsumP, hsumXY, sub_self,
    sub_zero, hrow, hcol, shannonEntropyPlan_def, shannonEntropy_def]
  ring

/-- Characterization of Weed's entropic radius via Shannon entropy:
$\mathfrak{D}_{U_o}(x, y) = \sup_{\Pi \in \Pi(x, y)} S(\Pi) - \inf_{\Pi \in \Pi(x, y)} S(\Pi)
= \sup_{\Pi, \Pi' \in \Pi(x, y)} (S(\Pi) - S(\Pi'))$. -/
theorem bregmanRadius_klUnitGen_eq_shannonEntropy {I J : ℕ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    bregmanRadius klUnitGen x y =
        sSup (shannonEntropyPlan '' transportPlans x y) -
          sInf (shannonEntropyPlan '' transportPlans x y) ∧
      bregmanRadius klUnitGen x y =
        sSup ((fun p : Matrix (Fin I) (Fin J) ℝ × Matrix (Fin I) (Fin J) ℝ ↦
            shannonEntropyPlan p.1 - shannonEntropyPlan p.2) ''
          (transportPlans x y ×ˢ transportPlans x y)) := by
  have hne : (transportPlans x y).Nonempty := transportPlans_nonempty hx hy
  have hcomp : IsCompact (transportPlans x y) := isCompact_transportPlans x y
  have hcont_S : ContinuousOn (fun P : Matrix (Fin I) (Fin J) ℝ ↦ shannonEntropyPlan P)
      (transportPlans x y) := by
    have hcont_kl : Continuous (fun P : Matrix (Fin I) (Fin J) ℝ ↦
        ∑ i, ∑ j, P i j * Real.log (P i j)) := by
      fun_prop
    exact hcont_kl.neg.continuousOn
  have hbdd_S_above : BddAbove (shannonEntropyPlan '' transportPlans x y) :=
    (hcomp.image_of_continuousOn hcont_S).bddAbove
  have hbdd_S_below : BddBelow (shannonEntropyPlan '' transportPlans x y) :=
    (hcomp.image_of_continuousOn hcont_S).bddBelow
  let c : ℝ := shannonEntropy x + shannonEntropy y
  have heq_P : ∀ {P : Matrix (Fin I) (Fin J) ℝ}, P ∈ transportPlans x y →
      planBregmanReal klUnitGen P (prodPlan x y) = -shannonEntropyPlan P + c := fun hP ↦ by
    simpa [c, add_assoc] using planBregmanReal_klUnitGen_eq_shannonEntropy hx hy hP
  have himg : (fun P ↦ planBregmanReal klUnitGen P (prodPlan x y)) '' transportPlans x y =
      (fun P ↦ -shannonEntropyPlan P + c) '' transportPlans x y := by
    ext r; simp only [mem_image]
    exact ⟨fun ⟨P, hP, h⟩ ↦ ⟨P, hP, h ▸ (heq_P hP).symm⟩,
      fun ⟨P, hP, h⟩ ↦ ⟨P, hP, h ▸ heq_P hP⟩⟩
  have hbdd_D_above : BddAbove ((fun P ↦ -shannonEntropyPlan P + c) '' transportPlans x y) := by
    rw [← himg]
    exact bddAbove_planBregmanReal_image isRegularBregmanGen_klUnitGen.isBregmanGen y hx
  have hbdd_D_below : BddBelow ((fun P ↦ -shannonEntropyPlan P + c) '' transportPlans x y) :=
    ⟨0, by
      rintro _ ⟨P, hP, rfl⟩
      dsimp only
      rw [← heq_P hP]
      exact planBregmanReal_prodPlan_nonneg isRegularBregmanGen_klUnitGen.isBregmanGen hx hy hP⟩
  have hsup_eq : bregmanRadius klUnitGen x y =
      -sInf (shannonEntropyPlan '' transportPlans x y) + c := by
    rw [bregmanRadius_def, himg]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      linarith [csInf_le hbdd_S_below ⟨P, hP, rfl⟩]
    · have hle : sInf (shannonEntropyPlan '' transportPlans x y) ≥
          c - sSup ((fun P ↦ -shannonEntropyPlan P + c) '' transportPlans x y) := by
        refine le_csInf (hne.image _) ?_
        rintro _ ⟨P, hP, rfl⟩
        have hle' := le_csSup hbdd_D_above ⟨P, hP, rfl⟩
        linarith
      linarith
  have hinf_zero : sInf ((fun P ↦ -shannonEntropyPlan P + c) '' transportPlans x y) = 0 := by
    refine le_antisymm ?_ (le_csInf (hne.image _) ?_)
    · refine csInf_le hbdd_D_below ⟨prodPlan x y, prodPlan_mem_transportPlans hx hy, ?_⟩
      dsimp only
      rw [← heq_P (prodPlan_mem_transportPlans hx hy)]
      exact (planBregmanReal_prodPlan_eq_zero_iff isRegularBregmanGen_klUnitGen.isBregmanGen
        hx hy (prodPlan_mem_transportPlans hx hy)).mpr rfl
    · rintro _ ⟨P, hP, rfl⟩
      dsimp only
      rw [← heq_P hP]
      exact planBregmanReal_prodPlan_nonneg isRegularBregmanGen_klUnitGen.isBregmanGen hx hy hP
  have hinf_eq : sInf ((fun P ↦ -shannonEntropyPlan P + c) '' transportPlans x y) =
      -sSup (shannonEntropyPlan '' transportPlans x y) + c := by
    refine le_antisymm ?_ ?_
    · have hle : sSup (shannonEntropyPlan '' transportPlans x y) ≤
          c - sInf ((fun P ↦ -shannonEntropyPlan P + c) '' transportPlans x y) := by
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨P, hP, rfl⟩
        have hle' := csInf_le hbdd_D_below ⟨P, hP, rfl⟩
        linarith
      linarith
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      linarith [le_csSup hbdd_S_above ⟨P, hP, rfl⟩]
  have hmain : bregmanRadius klUnitGen x y =
      sSup (shannonEntropyPlan '' transportPlans x y) -
        sInf (shannonEntropyPlan '' transportPlans x y) := by linarith
  refine ⟨hmain, ?_⟩
  rw [hmain]
  have hne2 : (transportPlans x y ×ˢ transportPlans x y).Nonempty := hne.prod hne
  have hbdd_diff : BddAbove ((fun p : Matrix (Fin I) (Fin J) ℝ × Matrix (Fin I) (Fin J) ℝ ↦
      shannonEntropyPlan p.1 - shannonEntropyPlan p.2) ''
      (transportPlans x y ×ˢ transportPlans x y)) := by
    refine ⟨sSup (shannonEntropyPlan '' transportPlans x y) -
      sInf (shannonEntropyPlan '' transportPlans x y), ?_⟩
    rintro _ ⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩
    exact sub_le_sub (le_csSup hbdd_S_above ⟨A, hA, rfl⟩) (csInf_le hbdd_S_below ⟨B, hB, rfl⟩)
  refine le_antisymm ?_ ?_
  · rw [sub_le_iff_le_add]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [← sub_le_iff_le_add']
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hle := le_csSup hbdd_diff ⟨(P, Q), ⟨hP, hQ⟩, rfl⟩
    linarith
  · refine csSup_le (hne2.image _) ?_
    rintro _ ⟨⟨P, Q⟩, ⟨hP, hQ⟩, rfl⟩
    exact sub_le_sub (le_csSup hbdd_S_above ⟨P, hP, rfl⟩) (csInf_le hbdd_S_below ⟨Q, hQ, rfl⟩)

/-- Closed-form radius parameter for `klUnitGen`:
$R_{U_o}(x, y) = e^{\mathfrak{D}_{U_o}(x, y)} / (1 + e^{\mathfrak{D}_{U_o}(x, y)})$. -/
theorem radiusParam_klUnitGen {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    radiusParam klUnitGen x y =
      Real.exp (bregmanRadius klUnitGen x y) / (1 + Real.exp (bregmanRadius klUnitGen x y)) :=
  radiusParamScalar_klUnitGen
    (bregmanRadius_nonneg isRegularBregmanGen_klUnitGen.isBregmanGen hx hy)

/-- Closed-form curvature bound for `klUnitGen`: $\nu_{U_o}(x, y) = 2$. -/
theorem curvatureBound_klUnitGen {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    (hxy : IsNontrivialTransport C x y) :
    curvatureBound klUnitGen x y = 2 := by
  have hR := (radiusParam_mem_Ioo_and_unitDeriv_le_curvatureBound
    isRegularBregmanGen_klUnitGen hx hy hxy).1
  exact curvatureBoundScalar_klUnitGen ⟨by linarith [hR.1], hR.2⟩

/-- Simplified admissible interval for `klUnitGen`:
$\left(0, \frac{\Delta_C(x, y) R_{U_o}(x, y)}{\mathfrak{D}_{U_o}(x, y)}\right] \cap
\left(0, \frac{\Delta_C(x, y)}{\mathfrak{D}_{U_o}(x, y) + \nu_{U_o}(x, y) - U_o'(1)}\right] =
\left(0, \frac{\Delta_C(x, y)}{1 + \mathfrak{D}_{U_o}(x, y)}\right]$. -/
theorem regAdmissibleInterval_klUnitGen {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    (hxy : IsNontrivialTransport C x y) :
    regAdmissibleInterval klUnitGen C x y =
      Ioc 0 (suboptimalityGap C x y / (1 + bregmanRadius klUnitGen x y)) := by
  have hD_pos : 0 < bregmanRadius klUnitGen x y :=
    bregmanRadius_pos isRegularBregmanGen_klUnitGen.isBregmanGen hx hy hxy
  have hΔ_pos : 0 < suboptimalityGap C x y := suboptimalityGap_pos hxy
  have hR_eq := radiusParam_klUnitGen hx hy
  have hν_eq := curvatureBound_klUnitGen hx hy hxy
  have hden : bregmanRadius klUnitGen x y + curvatureBound klUnitGen x y - unitDeriv klUnitGen 1 =
      1 + bregmanRadius klUnitGen x y := by
    rw [hν_eq, unitDeriv_klUnitGen_one]; ring
  have hle : suboptimalityGap C x y / (1 + bregmanRadius klUnitGen x y) ≤
      suboptimalityGap C x y * radiusParam klUnitGen x y / bregmanRadius klUnitGen x y := by
    rw [hR_eq, mul_div_assoc', div_div]
    have h1D_pos : 0 < 1 + bregmanRadius klUnitGen x y := by linarith
    have h1exp_pos : 0 < 1 + Real.exp (bregmanRadius klUnitGen x y) := by positivity
    rw [div_le_div_iff₀ h1D_pos (mul_pos h1exp_pos hD_pos)]
    have hD_le_exp : bregmanRadius klUnitGen x y ≤ Real.exp (bregmanRadius klUnitGen x y) := by
      linarith [Real.add_one_le_exp (bregmanRadius klUnitGen x y)]
    nlinarith
  rw [regAdmissibleInterval_def, hden, inter_eq_right.mpr (Ioc_subset_Ioc_right hle)]

/-- **Weed's Theorem 5 Specialization (eq. (5.1))**: for $U = U_o$, probability marginals
$x \in \mathcal{P}_I$ and $y \in \mathcal{P}_J$ with nontrivial transport cost, and any
$\varepsilon \in (0, \Delta_C(x, y) / (1 + \mathfrak{D}_{U_o}(x, y))]$,
$$\langle C, \Pi^{U_o}(C, x, y, \varepsilon) \rangle - \inf_{\Pi \in \Pi(x, y)} \langle C, \Pi
\rangle \le \Delta_C(x, y) \exp\left(-\frac{\Delta_C(x, y)}{\varepsilon} +
\mathfrak{D}_{U_o}(x, y) + 1\right).$$ -/
theorem regTransport_error_le_klUnitGen {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    (hxy : IsNontrivialTransport C x y)
    {ε : ℝ} (hε : ε ∈ Ioc 0 (suboptimalityGap C x y / (1 + bregmanRadius klUnitGen x y))) :
    transportCost C (regPlan klUnitGen C x y ε) - optimalValue C x y ≤
      suboptimalityGap C x y *
        Real.exp (-suboptimalityGap C x y / ε + bregmanRadius klUnitGen x y + 1) := by
  have hε_adm : ε ∈ regAdmissibleInterval klUnitGen C x y := by
    rwa [regAdmissibleInterval_klUnitGen C hx hy hxy]
  have hbound := regTransport_error_le isRegularBregmanGen_klUnitGen hx hy hxy hε_adm
  have hD_pos : 0 < bregmanRadius klUnitGen x y :=
    bregmanRadius_pos isRegularBregmanGen_klUnitGen.isBregmanGen hx hy hxy
  have h1D_pos : 0 < 1 + bregmanRadius klUnitGen x y := by linarith
  have hle_div : 1 + bregmanRadius klUnitGen x y ≤ suboptimalityGap C x y / ε :=
    (le_div_iff₀ hε.1).mpr (by rw [mul_comm]; exact (le_div_iff₀ h1D_pos).mp hε.2)
  have hτ_le : -suboptimalityGap C x y / ε + bregmanRadius klUnitGen x y +
      curvatureBound klUnitGen x y ≤ 1 := by
    rw [curvatureBound_klUnitGen hx hy hxy, neg_div]; linarith
  rw [derivInv_klUnitGen hτ_le, curvatureBound_klUnitGen hx hy hxy] at hbound
  simpa [show -suboptimalityGap C x y / ε + bregmanRadius klUnitGen x y + 2 - 1 =
    -suboptimalityGap C x y / ε + bregmanRadius klUnitGen x y + 1 by ring] using hbound

end Papers.arxiv_2309_11666
