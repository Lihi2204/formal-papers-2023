module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritro Pathak, "Open intervals in sums and
   products of Cantor sets", arXiv:2307.08135 (2023-07-16 preprint),
   https://arxiv.org/abs/2307.08135. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_08135.Prelims

/-!
# Products of Cantor Sets: Theorems 5 and 6, Section 7 ($I_1$–$I_4$), and Section 8 $C^1$ Products

This module formalizes all product results of `arXiv:2307.08135` via logarithmic thickness
transfer onto `MeasureTheory.sumset_eq_Icc_of_hasThickness`:

- **Section 8 $C^1$ products** (`c1ProdGamma`, `c1ProdInterval`,
  `c1ProdInterval_subset_of_normOne`, `c1ProdInterval_subset_of_hasDerivAt`,
  `c1ProdInterval_subset_rescaled`): for strictly increasing $\phi$ with $\phi(\theta) > 0$,
  $\phi(1) = 1$, and $0 < g_4 \le \phi' \le g_3$ on $[\theta_{\alpha, k}, 1]$ solving the
  Section 8 pair-count system, $I_{\alpha, \phi} \subseteq \Gamma_{\alpha, \phi}$ (plus the
  rescaled statement for general $\phi(1) > 0$).
- **Theorem 5** (`theorem5_prodInterval_subset`): $I_\alpha \subseteq \Gamma_\alpha$ for every
  $\alpha \in (0, 1)$, obtained cleanly at $\phi = \mathrm{id}$.
- **Theorem 6** (`heteroProdGamma`, `heteroProdChi`, `heteroProdIntervalLeft`,
  `heteroProdIntervalRight`, `theorem6_heteroProdIntervalLeft_subset`,
  `theorem6_heteroProdIntervalRight_subset`): both heterogeneous product intervals lie inside
  $\Gamma = \bigl\{\prod c_k \prod d_l : c_k \in C_{\alpha_k}, d_l \in C_{\beta_l}\bigr\}$.
- **Section 7 disjoint-subsequence splitting** (`splitProdI1`, `splitProdI2`, `splitProdI3`,
  `splitProdI4`, `section7_splitProd_I1_subset`, `section7_splitProd_I2_subset`,
  `section7_splitProd_I3_subset`, `section7_splitProd_I4_subset`): all four intervals
  $I_1, I_2, I_3, I_4$ (lines 1057–1070) are contained in the corresponding product set.

## Main declarations

- `Papers.arxiv_2307_08135.c1ProdGamma`, `Papers.arxiv_2307_08135.c1ProdInterval`,
  `Papers.arxiv_2307_08135.c1ProdInterval_subset_of_normOne`,
  `Papers.arxiv_2307_08135.c1ProdInterval_subset_of_hasDerivAt`,
  `Papers.arxiv_2307_08135.c1ProdInterval_subset_rescaled`
- `Papers.arxiv_2307_08135.theorem5_prodInterval_subset`
- `Papers.arxiv_2307_08135.heteroProdGamma`, `Papers.arxiv_2307_08135.heteroProdChi`,
  `Papers.arxiv_2307_08135.heteroProdIntervalLeft`,
  `Papers.arxiv_2307_08135.heteroProdIntervalRight`,
  `Papers.arxiv_2307_08135.theorem6_heteroProdIntervalLeft_subset`,
  `Papers.arxiv_2307_08135.theorem6_heteroProdIntervalRight_subset`
- `Papers.arxiv_2307_08135.splitProdI1`, `Papers.arxiv_2307_08135.splitProdI2`,
  `Papers.arxiv_2307_08135.splitProdI3`, `Papers.arxiv_2307_08135.splitProdI4`,
  `Papers.arxiv_2307_08135.section7_splitProd_I1_subset`,
  `Papers.arxiv_2307_08135.section7_splitProd_I2_subset`,
  `Papers.arxiv_2307_08135.section7_splitProd_I3_subset`,
  `Papers.arxiv_2307_08135.section7_splitProd_I4_subset`

## Source correspondence

- `main.tex`:
  - Section 6, Theorem 5 `\label{thm:thm3}` (lines 720–938): `theorem5_prodInterval_subset`
  - Section 7, Theorem 6 (lines 939–1025): `heteroProdGamma`, `heteroProdChi`,
    `heteroProdIntervalLeft`, `heteroProdIntervalRight`,
    `theorem6_heteroProdIntervalLeft_subset`, `theorem6_heteroProdIntervalRight_subset`
  - Section 7, disjoint-subsequence intervals $I_1$–$I_4$ (lines 1029–1072):
    `splitProdI1`–`splitProdI4`, `section7_splitProd_I1_subset`–`section7_splitProd_I4_subset`
  - Section 8, $C^1$ products (lines 1092–1113): `c1ProdGamma`, `c1ProdInterval`,
    `c1ProdInterval_subset_of_normOne`, `c1ProdInterval_subset_of_hasDerivAt`,
    `c1ProdInterval_subset_rescaled`

## Formalization Notes

See `README.md#formalization-notes` for the implicit $\phi(1) = 1$ normalization in the
Section 8 product interval formula (line 1103).
-/

@[expose] public section

namespace Papers.arxiv_2307_08135

open PaperLib.MeasureTheory Set Filter Real

section ProductDefinitions

/-- Section 8 $C^1$ product set $\Gamma_{\alpha, \phi, t} =
\bigl\{\prod_{k=1}^{2t} \phi(c_k) : c_k \in C_\alpha\bigr\}$. -/
noncomputable def c1ProdGamma (α : ℝ) (t : ℕ) (φ : ℝ → ℝ) : Set ℝ :=
  (fun x : Fin (2 * t) → ℝ ↦ ∏ j, φ (x j)) '' (Set.univ.pi fun _ ↦ centralCantorSet α)

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.c1ProdGamma`. -/
lemma c1ProdGamma_def (α : ℝ) (t : ℕ) (φ : ℝ → ℝ) :
    c1ProdGamma α t φ =
      (fun x : Fin (2 * t) → ℝ ↦ ∏ j, φ (x j)) ''
        (Set.univ.pi fun _ ↦ centralCantorSet α) := rfl

/-- Membership characterization for `Papers.arxiv_2307_08135.c1ProdGamma`. -/
@[simp, grind =]
lemma mem_c1ProdGamma_iff {α : ℝ} {t : ℕ} {φ : ℝ → ℝ} {z : ℝ} :
    z ∈ c1ProdGamma α t φ ↔
      ∃ c : Fin (2 * t) → ℝ, (∀ j, c j ∈ centralCantorSet α) ∧ ∏ j, φ (c j) = z := by
  simp [c1ProdGamma_def, Set.mem_image]

/-- Section 8 $C^1$ target product interval
$I_{\alpha, k, t, \phi} = \bigl[\phi(\theta_{\alpha, k})^{t + 1},
  \phi(\theta_{\alpha, k})^{t - 1}\bigr]$. -/
noncomputable def c1ProdInterval (α : ℝ) (k t : ℕ) (φ : ℝ → ℝ) : Set ℝ :=
  Set.Icc (φ (prodTheta α k) ^ (t + 1)) (φ (prodTheta α k) ^ (t - 1))

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.c1ProdInterval`. -/
lemma c1ProdInterval_def (α : ℝ) (k t : ℕ) (φ : ℝ → ℝ) :
    c1ProdInterval α k t φ =
      Set.Icc (φ (prodTheta α k) ^ (t + 1)) (φ (prodTheta α k) ^ (t - 1)) := rfl

/-- Heterogeneous product set $\Gamma(\alpha, \beta) =
\bigl\{\prod_{i=1}^n c_i \prod_{j=1}^p d_j : c_i \in C_{\alpha_i}, d_j \in C_{\beta_j}\bigr\}$. -/
noncomputable def heteroProdGamma {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ) : Set ℝ :=
  (fun cd : (Fin n → ℝ) × (Fin p → ℝ) ↦ (∏ i, cd.1 i) * (∏ j, cd.2 j)) ''
    ((Set.univ.pi fun i ↦ centralCantorSet (α i)) ×ˢ (Set.univ.pi fun j ↦ centralCantorSet (β j)))

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.heteroProdGamma`. -/
lemma heteroProdGamma_def {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ) :
    heteroProdGamma α β =
      (fun cd : (Fin n → ℝ) × (Fin p → ℝ) ↦ (∏ i, cd.1 i) * (∏ j, cd.2 j)) ''
        ((Set.univ.pi fun i ↦ centralCantorSet (α i)) ×ˢ
          (Set.univ.pi fun j ↦ centralCantorSet (β j))) := rfl

/-- Membership characterization for `Papers.arxiv_2307_08135.heteroProdGamma`. -/
@[simp, grind =]
lemma mem_heteroProdGamma_iff {n p : ℕ} {α : Fin n → ℝ} {β : Fin p → ℝ} {z : ℝ} :
    z ∈ heteroProdGamma α β ↔
      ∃ (c : Fin n → ℝ) (d : Fin p → ℝ),
        (∀ i, c i ∈ centralCantorSet (α i)) ∧ (∀ j, d j ∈ centralCantorSet (β j)) ∧
          (∏ i, c i) * (∏ j, d j) = z := by
  simp only [heteroProdGamma_def, Set.mem_image, Set.mem_prod, Set.mem_pi, Set.mem_univ,
    forall_true_left, Prod.exists]
  exact ⟨fun ⟨c, d, ⟨hc, hd⟩, hprod⟩ ↦ ⟨c, d, hc, hd, hprod⟩,
    fun ⟨c, d, hc, hd, hprod⟩ ↦ ⟨c, d, ⟨hc, hd⟩, hprod⟩⟩

/-- Scaling factor $\chi(\alpha, \beta) =
\prod_{i=1}^n \theta_{\alpha_i, k_{\alpha_i}}
  \prod_{j=1}^p \theta_{\beta_j, k_{\beta_j}}$. -/
noncomputable def heteroProdChi {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ) : ℝ :=
  (∏ i, prodTheta (α i) (prodExponent (α i))) *
    (∏ j, prodTheta (β j) (prodExponent (β j)))

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.heteroProdChi`. -/
lemma heteroProdChi_def {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ) :
    heteroProdChi α β =
      (∏ i, prodTheta (α i) (prodExponent (α i))) *
        (∏ j, prodTheta (β j) (prodExponent (β j))) := rfl

/-- First Theorem 6 target interval (line 980):
$\bigl[\bigl(\prod_{i=1}^p \theta_{\beta_i}\bigr) \theta_{\alpha_1},\
  \prod_{i=2}^p \theta_{\beta_i}\bigr]$. -/
noncomputable def heteroProdIntervalLeft {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ) :
    Set ℝ :=
  let a1 := if h : 0 < n then prodTheta (α ⟨0, h⟩) (prodExponent (α ⟨0, h⟩)) else 1
  let prodAll := ∏ j : Fin p, prodTheta (β j) (prodExponent (β j))
  let prodTail := ∏ j : Fin p,
    if 0 < j.val then prodTheta (β j) (prodExponent (β j)) else 1
  Set.Icc (prodAll * a1) prodTail

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.heteroProdIntervalLeft`. -/
lemma heteroProdIntervalLeft_def {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ) :
    heteroProdIntervalLeft α β =
      Set.Icc
        ((∏ j : Fin p, prodTheta (β j) (prodExponent (β j))) *
          (if h : 0 < n then prodTheta (α ⟨0, h⟩) (prodExponent (α ⟨0, h⟩)) else 1))
        (∏ j : Fin p, if 0 < j.val then prodTheta (β j) (prodExponent (β j)) else 1) := rfl

/-- Second Theorem 6 target interval (line 984):
$\bigl[\bigl(\prod_{i=1}^n \theta_{\alpha_i}\bigr) \theta_{\beta_1},\
  \prod_{i=2}^n \theta_{\alpha_i}\bigr]$. -/
noncomputable def heteroProdIntervalRight {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ) :
    Set ℝ :=
  heteroProdIntervalLeft β α

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.heteroProdIntervalRight`. -/
lemma heteroProdIntervalRight_def {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ) :
    heteroProdIntervalRight α β = heteroProdIntervalLeft β α := rfl

/-- Section 7 interval $I_1$ (line 1057):
$\bigl[\bigl(\prod_{i \in A} \theta_{\alpha_i}\bigr) \theta_{\beta_1},\
  \prod_{i \in A} \theta_{\alpha_i}\bigr]$. -/
noncomputable def splitProdI1 {k j : ℕ} (α : Fin k → ℝ) (β : Fin j → ℝ) (A : Finset (Fin k)) :
    Set ℝ :=
  let b1 := if h : 0 < j then prodTheta (β ⟨0, h⟩) (prodExponent (β ⟨0, h⟩)) else 1
  let prodA := ∏ i ∈ A, prodTheta (α i) (prodExponent (α i))
  Set.Icc (prodA * b1) prodA

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.splitProdI1`. -/
lemma splitProdI1_def {k j : ℕ} (α : Fin k → ℝ) (β : Fin j → ℝ) (A : Finset (Fin k)) :
    splitProdI1 α β A =
      Set.Icc
        ((∏ i ∈ A, prodTheta (α i) (prodExponent (α i))) *
          (if h : 0 < j then prodTheta (β ⟨0, h⟩) (prodExponent (β ⟨0, h⟩)) else 1))
        (∏ i ∈ A, prodTheta (α i) (prodExponent (α i))) := rfl

/-- Section 7 interval $I_2$ (line 1061):
$\bigl[\prod_{i=1}^j \theta_{\beta_i}, \prod_{i=2}^j \theta_{\beta_i}\bigr]$. -/
noncomputable def splitProdI2 {j : ℕ} (β : Fin j → ℝ) : Set ℝ :=
  Set.Icc
    (∏ i : Fin j, prodTheta (β i) (prodExponent (β i)))
    (∏ i : Fin j, if 0 < i.val then prodTheta (β i) (prodExponent (β i)) else 1)

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.splitProdI2`. -/
lemma splitProdI2_def {j : ℕ} (β : Fin j → ℝ) :
    splitProdI2 β =
      Set.Icc
        (∏ i : Fin j, prodTheta (β i) (prodExponent (β i)))
        (∏ i : Fin j, if 0 < i.val then prodTheta (β i) (prodExponent (β i)) else 1) := rfl

/-- Section 7 interval $I_3$ (line 1066):
$\bigl[\bigl(\prod_{i \in B} \theta_{\beta_i}\bigr) \theta_{\alpha_1},\
  \prod_{i \in B} \theta_{\beta_i}\bigr]$. -/
noncomputable def splitProdI3 {k j : ℕ} (α : Fin k → ℝ) (β : Fin j → ℝ) (B : Finset (Fin j)) :
    Set ℝ :=
  splitProdI1 β α B

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.splitProdI3`. -/
lemma splitProdI3_def {k j : ℕ} (α : Fin k → ℝ) (β : Fin j → ℝ) (B : Finset (Fin j)) :
    splitProdI3 α β B = splitProdI1 β α B := rfl

/-- Section 7 interval $I_4$ (line 1070):
$\bigl[\prod_{i=1}^k \theta_{\alpha_i}, \prod_{i=2}^k \theta_{\alpha_i}\bigr]$. -/
noncomputable def splitProdI4 {k : ℕ} (α : Fin k → ℝ) : Set ℝ :=
  splitProdI2 α

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.splitProdI4`. -/
lemma splitProdI4_def {k : ℕ} (α : Fin k → ℝ) :
    splitProdI4 α = splitProdI2 α := rfl

end ProductDefinitions

section HomogeneousAndC1Products

private lemma finset_prod_le_one_of_mem {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hi0 : 0 ≤ f i := hf0 i (Finset.mem_insert_self i s)
    have hi1 : f i ≤ 1 := hf1 i (Finset.mem_insert_self i s)
    have hs0 : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj)
    have hs1 : ∏ j ∈ s, f j ≤ 1 :=
      ih (fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hf1 j (Finset.mem_insert_of_mem hj))
    calc f i * ∏ j ∈ s, f j ≤ 1 * ∏ j ∈ s, f j := mul_le_mul_of_nonneg_right hi1 hs0
      _ = ∏ j ∈ s, f j := one_mul _
      _ ≤ 1 := hs1

private lemma finset_prod_le_prod_of_mem {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hi0 : 0 ≤ f i := hf0 i (Finset.mem_insert_self i s)
    have hig : f i ≤ g i := hfg i (Finset.mem_insert_self i s)
    have hs0 : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj)
    have hg0 : 0 ≤ g i := hi0.trans hig
    have hs_le : ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j :=
      ih (fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj))
    exact mul_le_mul hig hs_le hs0 hg0

private lemma real_log_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) : Real.log (∏ i ∈ s, f i) = ∑ i ∈ s, Real.log (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hi_pos : 0 < f i := hf i (Finset.mem_insert_self i s)
    have hs_pos : 0 < ∏ j ∈ s, f j :=
      Finset.prod_pos fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Real.log_mul hi_pos.ne' hs_pos.ne',
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma centralBranchLeft_all_true (α : ℝ) (k : ℕ) :
    centralBranchLeft α k (fun _ ↦ true) = prodTheta α k := by
  induction k with
  | zero => simp [prodTheta_def]
  | succ k ih =>
    have htail : Fin.tail (fun _ : Fin (k + 1) ↦ true) = (fun _ : Fin k ↦ true) := rfl
    rw [centralBranchLeft_succ, htail]
    simp only [↓reduceIte, ih, prodTheta_def, pow_succ']
    ring

private lemma negLog_biLipschitz_on_Icc {a b : ℝ} (ha : 0 < a) :
    StrictAntiOn (fun x : ℝ ↦ -Real.log x) (Set.Icc a b) ∧
      ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
        (1 / b) * (y - x) ≤ (-Real.log x) - (-Real.log y) ∧
          (-Real.log x) - (-Real.log y) ≤ (1 / a) * (y - x) := by
  refine ⟨fun x hx y hy hxy ↦ neg_lt_neg (Real.log_lt_log (ha.trans_le hx.1) hxy), ?_⟩
  intro x y hx hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hx_pos : 0 < x := ha.trans_le hx.1
    have hy_pos : 0 < y := hx_pos.trans hlt
    have hdiff_eq : (-Real.log x) - (-Real.log y) = Real.log (y / x) := by
      rw [Real.log_div hy_pos.ne' hx_pos.ne']; ring
    rw [hdiff_eq]
    have hyx_pos : 0 < y / x := div_pos hy_pos hx_pos
    have hlow : (1 : ℝ) - (y / x)⁻¹ ≤ Real.log (y / x) := Real.one_sub_inv_le_log_of_pos hyx_pos
    have hhigh : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos hyx_pos
    have hinv_eq : (1 : ℝ) - (y / x)⁻¹ = (y - x) / y := by
      field_simp [hx_pos.ne', hy_pos.ne']
    have hsub_eq : y / x - 1 = (y - x) / x := by
      field_simp [hx_pos.ne']
    have h1 : (1 / b) * (y - x) ≤ (y - x) / y := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy_pos hy.2
    have h2 : (y - x) / x ≤ (1 / a) * (y - x) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) ha hx.1
    exact ⟨h1.trans (hinv_eq ▸ hlow), hhigh.trans ((hsub_eq ▸ h2))⟩

private lemma c1Prod_branch_eq_Icc_of_normOne {α g₃ g₄ : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {k : ℕ} (hk : 1 ≤ k) (hg₄ : 0 < g₄) (hg₃₄ : g₄ ≤ g₃) {φ : ℝ → ℝ}
    (hφθ : 0 < φ (prodTheta α k)) (hφ1 : φ 1 = 1)
    (hmono : StrictMonoOn φ (Set.Icc (prodTheta α k) 1))
    (hlip : ∀ x y, x ∈ Set.Icc (prodTheta α k) 1 → y ∈ Set.Icc (prodTheta α k) 1 →
      x ≤ y → g₄ * (y - x) ≤ φ y - φ x ∧ φ y - φ x ≤ g₃ * (y - x))
    {t s p : ℕ} (ht : 2 ≤ t) (ht_eq : t = s + p)
    (hs : s = Nat.ceil ((g₃ / g₄) / φ (prodTheta α k) ^ (2 * t - 1)))
    (hp : p = if 1 / 3 < α then
      Nat.ceil (((g₃ / g₄) * ((3 * α - 1) / 2)) /
        (φ (prodTheta α k) ^ (2 * t - 1) * ((1 - α ^ 2) / 4)))
      else 0) :
    c1ProdInterval α k t φ ⊆
      (fun x : Fin (2 * t) → ℝ ↦ ∏ j, φ (x j)) ''
        (Set.univ.pi fun _ ↦ centralCantorSet α ∩ Set.Icc (prodTheta α k) 1) := by
  let θ := prodTheta α k
  have hθ_mem := (prodTheta_mem_Ioo h0 h1 hk).1
  have hφθ_lt1 : φ θ < 1 := by
    rw [← hφ1]
    exact hmono (left_mem_Icc.mpr hθ_mem.2.le) (right_mem_Icc.mpr hθ_mem.2.le) hθ_mem.2
  have hg₃ : 0 < g₃ := hg₄.trans_le hg₃₄
  let I₀ := Set.Icc θ 1
  have hI₀_branch : Set.Icc (centralBranchLeft α k (fun _ ↦ true))
      (centralBranchLeft α k (fun _ ↦ true) + ((1 - α) / 2) ^ k) = I₀ := by
    rw [centralBranchLeft_all_true α k, prodTheta_def]
    change Set.Icc (1 - ((1 - α) / 2) ^ k) (1 - ((1 - α) / 2) ^ k + ((1 - α) / 2) ^ k) =
      Set.Icc (1 - ((1 - α) / 2) ^ k) 1
    congr 1
    ring
  let K := centralCantorSet α ∩ I₀
  have hK_comp : IsCompact K := (isCompact_centralCantorSet h0.le h1).inter_right isClosed_Icc
  have hφ_cont : ContinuousOn φ I₀ := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / g₃, div_pos hε hg₃, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    rcases le_total x y with hxy' | hyx'
    · have hbd := hlip x y hx hy hxy'
      have hpos : 0 ≤ φ y - φ x := (mul_nonneg hg₄.le (sub_nonneg.mpr hxy')).trans hbd.1
      rw [abs_of_nonneg hpos]
      rw [abs_of_nonneg (sub_nonneg.mpr hxy')] at hxy
      calc φ y - φ x ≤ g₃ * (y - x) := hbd.2
        _ < g₃ * (ε / g₃) := mul_lt_mul_of_pos_left hxy hg₃
        _ = ε := mul_div_cancel₀ ε hg₃.ne'
    · have hbd := hlip y x hy hx hyx'
      have hpos : 0 ≤ φ x - φ y := (mul_nonneg hg₄.le (sub_nonneg.mpr hyx')).trans hbd.1
      rw [abs_sub_comm, abs_of_nonneg hpos]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx')] at hxy
      calc φ x - φ y ≤ g₃ * (x - y) := hbd.2
        _ < g₃ * (ε / g₃) := mul_lt_mul_of_pos_left hxy hg₃
        _ = ε := mul_div_cancel₀ ε hg₃.ne'
  let f : ℝ → ℝ := fun x ↦ -Real.log (φ x)
  have hφ_pos_on : ∀ x ∈ I₀, 0 < φ x := fun x hx ↦
    hφθ.trans_le (hmono.monotoneOn (left_mem_Icc.mpr hθ_mem.2.le) hx hx.1)
  have hf_cont : ContinuousOn f I₀ :=
    (Real.continuousOn_log.comp hφ_cont fun x hx ↦ (hφ_pos_on x hx).ne').neg
  let F0 := f '' K
  have hF0_comp : IsCompact F0 := hK_comp.image_of_continuousOn (hf_cont.mono inter_subset_right)
  have hθ_K : θ ∈ K := by
    refine ⟨?_, left_mem_Icc.mpr hθ_mem.2.le⟩
    change prodTheta α k ∈ centralCantorSet α
    rw [← centralBranchLeft_all_true α k]
    exact (centralBranchLeft_mem_centralCantorSet h0.le h1.le k _).1
  have h1_K : (1 : ℝ) ∈ K := ⟨one_mem_centralCantorSet α, right_mem_Icc.mpr hθ_mem.2.le⟩
  have hF0_ne : F0.Nonempty := ⟨f 1, mem_image_of_mem f h1_K⟩
  obtain ⟨hlog_anti, hlog_lip⟩ := negLog_biLipschitz_on_Icc hφθ
  have hf_anti : StrictAntiOn f I₀ := fun x hx y hy hxy ↦
    hlog_anti ⟨hmono.monotoneOn (left_mem_Icc.mpr hθ_mem.2.le) hx hx.1,
        hφ1 ▸ hmono.monotoneOn hx (right_mem_Icc.mpr hθ_mem.2.le) hx.2⟩
      ⟨hmono.monotoneOn (left_mem_Icc.mpr hθ_mem.2.le) hy hy.1,
        hφ1 ▸ hmono.monotoneOn hy (right_mem_Icc.mpr hθ_mem.2.le) hy.2⟩
      (hmono hx hy hxy)
  have hf_lip : ∀ x y, x ∈ I₀ → y ∈ I₀ → x ≤ y →
      g₄ * (y - x) ≤ f x - f y ∧ f x - f y ≤ (g₃ / φ θ) * (y - x) := by
    intro x y hx hy hxy
    have hxφ : φ x ∈ Set.Icc (φ θ) 1 :=
      ⟨hmono.monotoneOn (left_mem_Icc.mpr hθ_mem.2.le) hx hx.1,
        hφ1 ▸ hmono.monotoneOn hx (right_mem_Icc.mpr hθ_mem.2.le) hx.2⟩
    have hyφ : φ y ∈ Set.Icc (φ θ) 1 :=
      ⟨hmono.monotoneOn (left_mem_Icc.mpr hθ_mem.2.le) hy hy.1,
        hφ1 ▸ hmono.monotoneOn hy (right_mem_Icc.mpr hθ_mem.2.le) hy.2⟩
    have hφxy : φ x ≤ φ y := hmono.monotoneOn hx hy hxy
    obtain ⟨hl1, hl2⟩ := hlog_lip (φ x) (φ y) hxφ hyφ hφxy
    obtain ⟨hp1, hp2⟩ := hlip x y hx hy hxy
    rw [div_one, one_mul] at hl1
    rw [one_div_mul_eq_div] at hl2
    refine ⟨hl1.trans' hp1, hl2.trans ?_⟩
    rw [div_le_iff₀ hφθ]
    calc φ y - φ x ≤ g₃ * (y - x) := hp2
      _ = g₃ / φ θ * (y - x) * φ θ := by
          have hφne : φ θ ≠ 0 := hφθ.ne'
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, div_self hφne, mul_one]
  let c₁ := g₄
  let c₂ := g₃ / φ θ
  have hc₁_pos : 0 < c₁ := hg₄
  have hc₁₂ : c₁ ≤ c₂ := by
    dsimp [c₁, c₂]
    rw [le_div_iff₀ hφθ]
    calc g₄ * φ θ ≤ g₄ * 1 := mul_le_mul_of_nonneg_left hφθ_lt1.le hg₄.le
      _ ≤ g₃ := by linarith
  let τ := (c₁ / c₂) * ((1 - α) / (2 * α))
  have hτ_pos : 0 < τ := by
    have : 0 < 1 - α := by linarith
    dsimp [τ, c₁, c₂]; positivity
  have hT : HasThickness F0 τ := by
    have hT0 := hasThickness_image_of_strictAntiOn h0 h1 (fun _ ↦ true) hc₁_pos hc₁₂
      (hI₀_branch ▸ hf_anti) fun x y hx hy hxy ↦
        hf_lip x y (hI₀_branch ▸ hx) (hI₀_branch ▸ hy) hxy
    rwa [hI₀_branch] at hT0
  have hinf : sInf F0 = 0 := by
    have hf1_eq : f 1 = 0 := by dsimp [f]; rw [hφ1, Real.log_one, neg_zero]
    rw [← hf1_eq]
    refine le_antisymm (csInf_le hF0_comp.bddBelow (mem_image_of_mem f h1_K))
      (le_csInf hF0_ne ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hf_anti.antitoneOn hx.2 h1_K.2 hx.2.2
  have hsup : sSup F0 = -Real.log (φ θ) := by
    refine le_antisymm (csSup_le hF0_ne ?_)
      (le_csSup hF0_comp.bddAbove (mem_image_of_mem f hθ_K))
    rintro _ ⟨x, hx, rfl⟩
    exact hf_anti.antitoneOn hθ_K.2 hx.2 hx.2.1
  have hφ_pow_le : φ θ ^ (2 * t - 1) ≤ φ θ :=
    pow_le_of_le_one hφθ.le hφθ_lt1.le (by omega)
  have hφ_pow_pos : 0 < φ θ ^ (2 * t - 1) := pow_pos hφθ _
  have hs_pos : 1 ≤ s := by
    rw [hs]
    refine Nat.ceil_pos.mpr (div_pos (div_pos hg₃ hg₄) hφ_pow_pos)
  have hs_le : (g₃ / g₄) / φ θ ≤ (s : ℝ) := by
    rw [hs]
    refine le_trans ?_ (Nat.le_ceil _)
    exact div_le_div_of_nonneg_left (div_nonneg hg₃.le hg₄.le) hφ_pow_pos hφ_pow_le
  have h2t_tau : 1 ≤ ((2 * t : ℝ) - 1) * τ := by
    have hτ_eq : τ = (g₄ / g₃) * φ θ * ((1 - α) / (2 * α)) := by
      dsimp [τ, c₁, c₂]
      field_simp [hg₃.ne', hg₄.ne', hφθ.ne']
    rw [hτ_eq]
    by_cases hgt : 1 / 3 < α
    · have hp_le : ((g₃ / g₄) * ((3 * α - 1) / 2)) / (φ θ * ((1 - α ^ 2) / 4)) ≤ (p : ℝ) := by
        rw [hp]
        simp only [hgt, ↓reduceIte]
        refine le_trans ?_ (Nat.le_ceil _)
        have h1a2 : 0 < 1 - α ^ 2 := by nlinarith
        exact div_le_div_of_nonneg_left (mul_nonneg (div_nonneg hg₃.le hg₄.le) (by linarith))
          (mul_pos hφ_pow_pos (by linarith)) (mul_le_mul_of_nonneg_right hφ_pow_le (by linarith))
      have h1a2 : 0 < 1 - α ^ 2 := by nlinarith
      have hp_rew : ((g₃ / g₄) * ((3 * α - 1) / 2)) / (φ θ * ((1 - α ^ 2) / 4)) =
          ((g₃ / g₄) / φ θ) * (2 * (3 * α - 1) / (1 - α ^ 2)) := by
        field_simp [hg₃.ne', hg₄.ne', hφθ.ne', h1a2.ne']
        ring
      rw [hp_rew] at hp_le
      have h2t_ge : ((g₃ / g₄) / φ θ) * (1 + 4 * (3 * α - 1) / (1 - α ^ 2)) ≤
          (2 * t : ℝ) - 1 := by
        have ht_cast : (2 * t : ℝ) - 1 = (2 * (s : ℝ) - 1) + 2 * (p : ℝ) := by
          rw [ht_eq]; push_cast; ring
        have h2s_ge : (g₃ / g₄) / φ θ ≤ 2 * (s : ℝ) - 1 := by
          have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs_pos
          linarith
        have heq_r : ((g₃ / g₄) / φ θ) * (1 + 4 * (3 * α - 1) / (1 - α ^ 2)) =
            (g₃ / g₄) / φ θ + 2 * (((g₃ / g₄) / φ θ) * (2 * (3 * α - 1) / (1 - α ^ 2))) := by
          ring
        linarith
      have halg : ((g₃ / g₄) / φ θ) * (1 + 4 * (3 * α - 1) / (1 - α ^ 2)) *
          ((g₄ / g₃) * φ θ * ((1 - α) / (2 * α))) =
          (1 - α) / (2 * α) + 2 * (3 * α - 1) / (α * (1 + α)) := by
        have h1pa : 1 + α ≠ 0 := by linarith
        have h1ma : 1 - α ≠ 0 := by linarith
        have hid_cancel : ((g₃ / g₄) / φ θ) * ((g₄ / g₃) * φ θ) = 1 := by
          have hne1 : g₃ ≠ 0 := hg₃.ne'
          have hne2 : g₄ ≠ 0 := hg₄.ne'
          have hne3 : φ θ ≠ 0 := hφθ.ne'
          field_simp [hne1, hne2, hne3]
        calc ((g₃ / g₄) / φ θ) * (1 + 4 * (3 * α - 1) / (1 - α ^ 2)) *
              ((g₄ / g₃) * φ θ * ((1 - α) / (2 * α)))
            = (((g₃ / g₄) / φ θ) * ((g₄ / g₃) * φ θ)) *
                ((1 + 4 * (3 * α - 1) / (1 - α ^ 2)) * ((1 - α) / (2 * α))) := by ring
          _ = (1 + 4 * (3 * α - 1) / (1 - α ^ 2)) * ((1 - α) / (2 * α)) := by
                rw [hid_cancel, one_mul]
          _ = (1 - α) / (2 * α) + 2 * (3 * α - 1) / (α * (1 + α)) := by
                have heq : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
                field_simp [h0.ne', h1a2.ne', h1pa, h1ma]
                ring
      have hquad : 1 ≤ (1 - α) / (2 * α) + 2 * (3 * α - 1) / (α * (1 + α)) := by
        rw [← sub_nonneg]
        have h1pa : 0 < 1 + α := by linarith
        have heq : (1 - α) / (2 * α) + 2 * (3 * α - 1) / (α * (1 + α)) - 1 =
            (3 * α - 1) * (3 - α) / (2 * α * (1 + α)) := by
          field_simp [h0.ne', h1pa.ne']
          ring
        rw [heq]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      calc 1 ≤ (1 - α) / (2 * α) + 2 * (3 * α - 1) / (α * (1 + α)) := hquad
        _ = ((g₃ / g₄) / φ θ) * (1 + 4 * (3 * α - 1) / (1 - α ^ 2)) *
            ((g₄ / g₃) * φ θ * ((1 - α) / (2 * α))) := halg.symm
        _ ≤ ((2 * t : ℝ) - 1) * ((g₄ / g₃) * φ θ * ((1 - α) / (2 * α))) :=
            mul_le_mul_of_nonneg_right h2t_ge (by positivity)
    · have htau_ge : 1 ≤ (1 - α) / (2 * α) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2t_ge : (g₃ / g₄) / φ θ ≤ (2 * t : ℝ) - 1 := by
        have ht_cast : (2 * t : ℝ) - 1 = (2 * (s : ℝ) - 1) + 2 * (p : ℝ) := by
          rw [ht_eq]; push_cast; ring
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs_pos
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        linarith
      calc 1 ≤ ((g₃ / g₄) / φ θ) * ((g₄ / g₃) * φ θ) * ((1 - α) / (2 * α)) := by
            have hid : ((g₃ / g₄) / φ θ) * ((g₄ / g₃) * φ θ) = 1 := by
              have hg : g₃ ≠ 0 := hg₃.ne'
              have hφne : φ θ ≠ 0 := hφθ.ne'
              field_simp [hg, hg₄.ne', hφne]
            rw [hid, one_mul]
            exact htau_ge
        _ = ((g₃ / g₄) / φ θ) * ((g₄ / g₃) * φ θ * ((1 - α) / (2 * α))) := by ring
        _ ≤ ((2 * t : ℝ) - 1) * ((g₄ / g₃) * φ θ * ((1 - α) / (2 * α))) :=
            mul_le_mul_of_nonneg_right h2t_ge (by positivity)
  have hgap_cov : ∀ (j₀ : Fin (2 * t)) (u v : ℝ), IsBoundedGap F0 u v →
      v - u ≤ ∑ _j ∈ Finset.univ.erase j₀,
        min (sSup F0 - sInf F0) ((τ / (1 + τ)) * ((1 + τ) * (v - u))) := by
    intro j₀ u v huv
    rw [isBoundedGap_iff] at huv
    have huv_le : v - u ≤ sSup F0 - sInf F0 :=
      sub_le_sub (le_csSup hF0_comp.bddAbove huv.2.2.1) (csInf_le hF0_comp.bddBelow huv.2.1)
    have ht_eq' : (τ / (1 + τ)) * ((1 + τ) * (v - u)) = τ * (v - u) := by
      have hpos : 0 < 1 + τ := by linarith
      field_simp [hpos.ne']
    rw [ht_eq']
    have hcard : ((Finset.univ.erase j₀ : Finset (Fin (2 * t))).card : ℝ) = (2 * t : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin,
        Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hcard_ge1 : (1 : ℝ) ≤ (2 * t : ℝ) - 1 := by
      have hle : (1 : ℕ) ≤ 2 * t - 1 := by omega
      have hcast : (1 : ℝ) ≤ ((2 * t - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hle
      rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_min_of_nonneg _ _ (by linarith)]
    refine le_min ?_ ?_
    · exact huv_le.trans (le_mul_of_one_le_left
        (sub_nonneg.mpr (csInf_le_csSup hF0_ne hF0_comp.bddBelow hF0_comp.bddAbove)) hcard_ge1)
    · rw [← mul_assoc]
      exact le_mul_of_one_le_left (sub_nonneg.mpr huv.1.le) h2t_tau
  have hsum := sumset_eq_Icc_of_hasThickness (k := 2 * t) (fun _ ↦ F0) (fun _ ↦ τ)
    (fun _ ↦ hF0_comp) (fun _ ↦ hF0_ne) (fun _ ↦ hτ_pos) (fun _ ↦ hT) hgap_cov
  have hsum_eq : (fun x : Fin (2 * t) → ℝ ↦ ∑ j, x j) '' (Set.univ.pi fun _ ↦ F0) =
      Set.Icc 0 ((2 * t : ℝ) * (-Real.log (φ θ))) := by
    simpa [hinf, hsup, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using hsum
  intro z hz
  rw [c1ProdInterval_def] at hz
  have hφθ_pow2t : φ θ ^ (2 * t) ≤ z := by
    calc φ θ ^ (2 * t) ≤ φ θ ^ (t + 1) :=
          pow_le_pow_of_le_one hφθ.le hφθ_lt1.le (by omega)
      _ ≤ z := hz.1
  have hz_le1 : z ≤ 1 := by
    calc z ≤ φ θ ^ (t - 1) := hz.2
      _ ≤ 1 := pow_le_one₀ hφθ.le hφθ_lt1.le
  have hz_pos : 0 < z := (pow_pos hφθ (2 * t)).trans_le hφθ_pow2t
  have hlog_mem : -Real.log z ∈ Set.Icc 0 ((2 * t : ℝ) * (-Real.log (φ θ))) := by
    refine ⟨neg_nonneg.mpr (Real.log_nonpos hz_pos.le hz_le1), ?_⟩
    have hlog_le : Real.log (φ θ ^ (2 * t)) ≤ Real.log z :=
      Real.log_le_log (pow_pos hφθ (2 * t)) hφθ_pow2t
    rw [Real.log_pow] at hlog_le
    have h2t_cast : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
    rw [h2t_cast] at hlog_le
    linarith
  rw [← hsum_eq] at hlog_mem
  obtain ⟨y, hy, hy_sum⟩ := hlog_mem
  choose c hc_mem hc_eq using fun j ↦ hy j (mem_univ j)
  refine ⟨c, fun j _ ↦ hc_mem j, ?_⟩
  have hprod_pos : ∀ j, 0 < φ (c j) := fun j ↦ hφ_pos_on (c j) (hc_mem j).2
  have hexp : ∏ j : Fin (2 * t), φ (c j) = Real.exp (∑ j : Fin (2 * t), Real.log (φ (c j))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ (Real.exp_log (hprod_pos j)).symm
  change ∏ j : Fin (2 * t), φ (c j) = z
  rw [hexp]
  have hlog_sum : ∑ j : Fin (2 * t), Real.log (φ (c j)) = Real.log z := by
    have : ∑ j : Fin (2 * t), (-Real.log (φ (c j))) = -Real.log z := by
      calc ∑ j : Fin (2 * t), (-Real.log (φ (c j)))
          = ∑ j : Fin (2 * t), y j := Finset.sum_congr rfl fun j _ ↦ hc_eq j
        _ = -Real.log z := hy_sum
    rw [Finset.sum_neg_distrib] at this
    linarith
  rw [hlog_sum, Real.exp_log hz_pos]

/-- **Section 8 $C^1$ products (normalized $\phi(1) = 1$)**: if $\alpha \in (0, 1)$, $k \ge 1$,
$\phi$ is strictly increasing and bi-Lipschitz with constants $0 < g_4 \le g_3$ on
$[\theta_{\alpha, k}, 1]$ with $\phi(\theta_{\alpha, k}) > 0$ and $\phi(1) = 1$, and
$(t, s, p)$ solves the Section 8 pair-count equations, then
$I_{\alpha, k, t, \phi} \subseteq \Gamma_{\alpha, \phi, t}$. -/
theorem c1ProdInterval_subset_of_normOne {α g₃ g₄ : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {k : ℕ} (hk : 1 ≤ k) (hg₄ : 0 < g₄) (hg₃₄ : g₄ ≤ g₃) {φ : ℝ → ℝ}
    (hφθ : 0 < φ (prodTheta α k)) (hφ1 : φ 1 = 1)
    (hmono : StrictMonoOn φ (Set.Icc (prodTheta α k) 1))
    (hlip : ∀ x y, x ∈ Set.Icc (prodTheta α k) 1 → y ∈ Set.Icc (prodTheta α k) 1 →
      x ≤ y → g₄ * (y - x) ≤ φ y - φ x ∧ φ y - φ x ≤ g₃ * (y - x))
    {t s p : ℕ} (ht : 2 ≤ t) (ht_eq : t = s + p)
    (hs : s = Nat.ceil ((g₃ / g₄) / φ (prodTheta α k) ^ (2 * t - 1)))
    (hp : p = if 1 / 3 < α then
      Nat.ceil (((g₃ / g₄) * ((3 * α - 1) / 2)) /
        (φ (prodTheta α k) ^ (2 * t - 1) * ((1 - α ^ 2) / 4)))
      else 0) :
    c1ProdInterval α k t φ ⊆ c1ProdGamma α t φ := by
  intro z hz
  have hz_branch := c1Prod_branch_eq_Icc_of_normOne h0 h1 hk hg₄ hg₃₄ hφθ hφ1 hmono hlip
    ht ht_eq hs hp hz
  obtain ⟨c, hc, rfl⟩ := hz_branch
  exact mem_c1ProdGamma_iff.mpr ⟨c, fun j ↦ (hc j (mem_univ j)).1, rfl⟩

/-- **Section 8 $C^1$ products ($C^1$ derivative hypothesis, normalized $\phi(1) = 1$)**:
if $\phi$ has derivative $\phi'$ on $[\theta_{\alpha, k}, 1]$ satisfying
$0 < g_4 \le \phi'(x) \le g_3$, $\phi(\theta_{\alpha, k}) > 0$, $\phi(1) = 1$, and $(t, s, p)$
solves the Section 8 pair-count equations, then
$I_{\alpha, k, t, \phi} \subseteq \Gamma_{\alpha, \phi, t}$. -/
theorem c1ProdInterval_subset_of_hasDerivAt {α g₃ g₄ : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {k : ℕ} (hk : 1 ≤ k) (hg₄ : 0 < g₄) (hg₃₄ : g₄ ≤ g₃) {φ φ' : ℝ → ℝ}
    (hφθ : 0 < φ (prodTheta α k)) (hφ1 : φ 1 = 1)
    (hderiv : ∀ x ∈ Set.Icc (prodTheta α k) 1,
      HasDerivWithinAt φ (φ' x) (Set.Icc (prodTheta α k) 1) x)
    (hbd : ∀ x ∈ Set.Icc (prodTheta α k) 1, g₄ ≤ φ' x ∧ φ' x ≤ g₃)
    {t s p : ℕ} (ht : 2 ≤ t) (ht_eq : t = s + p)
    (hs : s = Nat.ceil ((g₃ / g₄) / φ (prodTheta α k) ^ (2 * t - 1)))
    (hp : p = if 1 / 3 < α then
      Nat.ceil (((g₃ / g₄) * ((3 * α - 1) / 2)) /
        (φ (prodTheta α k) ^ (2 * t - 1) * ((1 - α ^ 2) / 4)))
      else 0) :
    c1ProdInterval α k t φ ⊆ c1ProdGamma α t φ := by
  have hcont : ContinuousOn φ (Set.Icc (prodTheta α k) 1) :=
    fun x hx ↦ (hderiv x hx).continuousWithinAt
  have hlip : ∀ x y, x ∈ Set.Icc (prodTheta α k) 1 → y ∈ Set.Icc (prodTheta α k) 1 →
      x ≤ y → g₄ * (y - x) ≤ φ y - φ x ∧ φ y - φ x ≤ g₃ * (y - x) := by
    intro x y hx hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hsub : Set.Icc x y ⊆ Set.Icc (prodTheta α k) 1 := Icc_subset_Icc hx.1 hy.2
      have hderiv_xy : ∀ z ∈ Set.Ioo x y, HasDerivAt φ (φ' z) z := by
        intro z hz
        have hz' : z ∈ Set.Icc (prodTheta α k) 1 := hsub (Ioo_subset_Icc_self hz)
        have hIoo : Set.Ioo x y ∈ nhds z := isOpen_Ioo.mem_nhds hz
        have hIcc : Set.Icc (prodTheta α k) 1 ∈ nhds z :=
          mem_of_superset hIoo (fun _ hw ↦ hsub (Ioo_subset_Icc_self hw))
        exact (hderiv z hz').hasDerivAt hIcc
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ φ' hlt (hcont.mono hsub) hderiv_xy
      have hc' := hbd c (hsub (Ioo_subset_Icc_self hc))
      have hpos : 0 < y - x := sub_pos.mpr hlt
      rw [eq_div_iff hpos.ne'] at hmv
      constructor <;> nlinarith
  have hmono : StrictMonoOn φ (Set.Icc (prodTheta α k) 1) := fun x hx y hy hxy ↦ by
    have := (hlip x y hx hy hxy.le).1
    have : 0 < g₄ * (y - x) := mul_pos hg₄ (sub_pos.mpr hxy)
    linarith
  exact c1ProdInterval_subset_of_normOne h0 h1 hk hg₄ hg₃₄ hφθ hφ1 hmono hlip ht ht_eq hs hp

/-- **Section 8 $C^1$ products (rescaled for general $\phi(1) > 0$)**: without assuming
$\phi(1) = 1$, replacing $\phi(\theta)$ by $\phi(\theta) / \phi(1)$ in the pair-count equations
yields $\bigl[\phi(\theta)^{t + 1} \phi(1)^{t - 1},\
  \phi(\theta)^{t - 1} \phi(1)^{t + 1}\bigr] \subseteq \Gamma_{\alpha, \phi, t}$. -/
theorem c1ProdInterval_subset_rescaled {α g₃ g₄ : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {k : ℕ} (hk : 1 ≤ k) (hg₄ : 0 < g₄) (hg₃₄ : g₄ ≤ g₃) {φ : ℝ → ℝ}
    (hφθ : 0 < φ (prodTheta α k)) (hφ1 : 0 < φ 1)
    (hmono : StrictMonoOn φ (Set.Icc (prodTheta α k) 1))
    (hlip : ∀ x y, x ∈ Set.Icc (prodTheta α k) 1 → y ∈ Set.Icc (prodTheta α k) 1 →
      x ≤ y → g₄ * (y - x) ≤ φ y - φ x ∧ φ y - φ x ≤ g₃ * (y - x))
    {t s p : ℕ} (ht : 2 ≤ t) (ht_eq : t = s + p)
    (hs : s = Nat.ceil ((g₃ / g₄) / (φ (prodTheta α k) / φ 1) ^ (2 * t - 1)))
    (hp : p = if 1 / 3 < α then
      Nat.ceil (((g₃ / g₄) * ((3 * α - 1) / 2)) /
        ((φ (prodTheta α k) / φ 1) ^ (2 * t - 1) * ((1 - α ^ 2) / 4)))
      else 0) :
    Set.Icc
        (φ (prodTheta α k) ^ (t + 1) * φ 1 ^ (t - 1))
        (φ (prodTheta α k) ^ (t - 1) * φ 1 ^ (t + 1)) ⊆
      c1ProdGamma α t φ := by
  let ψ : ℝ → ℝ := fun x ↦ φ x / φ 1
  have hψθ : 0 < ψ (prodTheta α k) := div_pos hφθ hφ1
  have hψ1 : ψ 1 = 1 := div_self hφ1.ne'
  have hψ_mono : StrictMonoOn ψ (Set.Icc (prodTheta α k) 1) :=
    fun x hx y hy hxy ↦ div_lt_div_of_pos_right (hmono hx hy hxy) hφ1
  have hψ_lip : ∀ x y, x ∈ Set.Icc (prodTheta α k) 1 → y ∈ Set.Icc (prodTheta α k) 1 →
      x ≤ y → (g₄ / φ 1) * (y - x) ≤ ψ y - ψ x ∧ ψ y - ψ x ≤ (g₃ / φ 1) * (y - x) := by
    intro x y hx hy hxy
    have hxy_lip := hlip x y hx hy hxy
    have hdiff : ψ y - ψ x = (φ y - φ x) / φ 1 := by dsimp [ψ]; ring
    rw [hdiff, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact ⟨div_le_div_of_nonneg_right hxy_lip.1 hφ1.le,
      div_le_div_of_nonneg_right hxy_lip.2 hφ1.le⟩
  have hratio : (g₃ / φ 1) / (g₄ / φ 1) = g₃ / g₄ := by field_simp [hφ1.ne']
  have hsub := c1ProdInterval_subset_of_normOne h0 h1 hk (div_pos hg₄ hφ1)
    (div_le_div_of_nonneg_right hg₃₄ hφ1.le) hψθ hψ1 hψ_mono hψ_lip ht ht_eq
    (by simpa [ψ, hratio] using hs) (by simpa [ψ, hratio] using hp)
  intro z hz
  have hz_ψ : z / φ 1 ^ (2 * t) ∈ c1ProdInterval α k t ψ := by
    rw [c1ProdInterval_def]
    dsimp [ψ]
    have h2t : φ 1 ^ (2 * t) = φ 1 ^ (t + 1) * φ 1 ^ (t - 1) := by
      rw [← pow_add]; congr 1; omega
    have h2t' : φ 1 ^ (2 * t) = φ 1 ^ (t - 1) * φ 1 ^ (t + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpow_pos : 0 < φ 1 ^ (2 * t) := pow_pos hφ1 _
    rw [div_pow, div_pow]
    refine ⟨(div_le_div_iff₀ (pow_pos hφ1 _) hpow_pos).mpr ?_,
      (div_le_div_iff₀ hpow_pos (pow_pos hφ1 _)).mpr ?_⟩
    · calc φ (prodTheta α k) ^ (t + 1) * φ 1 ^ (2 * t)
          = (φ (prodTheta α k) ^ (t + 1) * φ 1 ^ (t - 1)) * φ 1 ^ (t + 1) := by
              rw [h2t]; ring
        _ ≤ z * φ 1 ^ (t + 1) := mul_le_mul_of_nonneg_right hz.1 (pow_nonneg hφ1.le _)
    · calc z * φ 1 ^ (t - 1)
          ≤ (φ (prodTheta α k) ^ (t - 1) * φ 1 ^ (t + 1)) * φ 1 ^ (t - 1) :=
              mul_le_mul_of_nonneg_right hz.2 (pow_nonneg hφ1.le _)
        _ = φ (prodTheta α k) ^ (t - 1) * φ 1 ^ (2 * t) := by
              rw [h2t']; ring
  obtain ⟨c, hc_mem, hc_prod⟩ := mem_c1ProdGamma_iff.mp (hsub hz_ψ)
  refine mem_c1ProdGamma_iff.mpr ⟨c, hc_mem, ?_⟩
  have hprod_ψ : ∏ j : Fin (2 * t), ψ (c j) = (∏ j : Fin (2 * t), φ (c j)) / φ 1 ^ (2 * t) := by
    dsimp [ψ]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
  rw [hprod_ψ] at hc_prod
  have hpow_ne : φ 1 ^ (2 * t) ≠ 0 := (pow_pos hφ1 _).ne'
  exact (div_left_inj₀ hpow_ne).mp hc_prod

/-- **Theorem 5**: For every $\alpha \in (0, 1)$, the product interval
$I_\alpha = \bigl[\theta_{\alpha, k_\alpha}^{t_\alpha + 1},
  \theta_{\alpha, k_\alpha}^{t_\alpha - 1}\bigr]$ is contained in
$\Gamma_\alpha = \bigl\{\prod_{k=1}^{2 t_\alpha} c_k : c_k \in C_\alpha\bigr\}$. -/
theorem theorem5_prodInterval_subset {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    prodInterval α ⊆ prodGamma α := by
  obtain ⟨hk_ge1, ht_ge2, ht_eq, _⟩ := prodParams_spec h0 h1
  have hθ_mem := (prodTheta_mem_Ioo h0 h1 hk_ge1).1
  have hsub := c1ProdInterval_subset_of_normOne h0 h1 hk_ge1 zero_lt_one le_rfl (φ := id)
    hθ_mem.1 rfl (fun _ _ _ _ hxy ↦ hxy)
    (fun x y _ _ _ ↦ ⟨by dsimp; linarith, by dsimp; linarith⟩)
    ht_ge2 ht_eq (by rw [prodS_def]; simp) (by rw [prodP_def]; simp)
  intro z hz
  rw [prodInterval_def] at hz
  have hz' : z ∈ c1ProdInterval α (prodExponent α) (prodPairCount α) id := by
    simpa [c1ProdInterval_def] using hz
  obtain ⟨c, hc_mem, hc_prod⟩ := mem_c1ProdGamma_iff.mp (hsub hz')
  exact mem_prodGamma_iff.mpr ⟨c, hc_mem, by simpa using hc_prod⟩

end HomogeneousAndC1Products

section HeterogeneousAndSplitProducts

private lemma heteroProd_component_facts {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    let u := (1 + γ) / 2
    let r := (1 - γ) / 2
    let F := (fun x : ℝ ↦ -Real.log x) '' (centralCantorSet γ ∩ Set.Icc u 1)
    let τ := u * r / γ
    IsCompact F ∧ F.Nonempty ∧ 0 < τ ∧ HasThickness F τ ∧
      sInf F = 0 ∧ sSup F = -Real.log u ∧
      r < τ / (1 + τ) ∧
      r < sSup F - sInf F ∧
      sSup F - sInf F < 1 := by
  intro u r F τ
  have hu_mem : u ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hu_pos : 0 < u := by linarith [hu_mem.1]
  have hr_pos : 0 < r := by dsimp [r]; linarith
  let w₁ : Fin 1 → Bool := fun _ ↦ true
  have hI₀ : Set.Icc (centralBranchLeft γ 1 w₁) (centralBranchLeft γ 1 w₁ + r ^ 1) =
      Set.Icc u 1 := by
    simp only [centralBranchLeft_succ, w₁, ↓reduceIte, centralBranchLeft_zero, mul_zero,
      add_zero, pow_one]
    dsimp [u, r]
    congr 1
    ring
  let K := centralCantorSet γ ∩ Set.Icc u 1
  have hK_comp : IsCompact K := (isCompact_centralCantorSet h0.le h1).inter_right isClosed_Icc
  have hcont : ContinuousOn (fun x : ℝ ↦ -Real.log x) (Set.Icc u 1) :=
    (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (hu_pos.trans_le (Set.mem_Icc.mp hx).1)).neg
  have hF_comp : IsCompact F := hK_comp.image_of_continuousOn (hcont.mono inter_subset_right)
  have ha_mem : u ∈ K :=
    ⟨one_add_div_two_mem_centralCantorSet h0.le h1.le, left_mem_Icc.mpr hu_mem.2.le⟩
  have hb_mem : (1 : ℝ) ∈ K := ⟨one_mem_centralCantorSet γ, right_mem_Icc.mpr hu_mem.2.le⟩
  have hF_ne : F.Nonempty := ⟨-Real.log 1, mem_image_of_mem _ hb_mem⟩
  obtain ⟨hanti, hlip⟩ := negLog_biLipschitz_on_Icc hu_pos
  have hinf : sInf F = 0 := by
    rw [show (0 : ℝ) = -Real.log 1 by simp]
    refine le_antisymm (csInf_le hF_comp.bddBelow (mem_image_of_mem _ hb_mem))
      (le_csInf hF_ne ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hanti.antitoneOn hx.2 hb_mem.2 hx.2.2
  have hsup : sSup F = -Real.log u := by
    refine le_antisymm (csSup_le hF_ne ?_)
      (le_csSup hF_comp.bddAbove (mem_image_of_mem _ ha_mem))
    rintro _ ⟨x, hx, rfl⟩
    exact hanti.antitoneOn ha_mem.2 hx.2 hx.2.1
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hT_raw := hasThickness_image_of_strictAntiOn h0 h1 w₁ zero_lt_one
    (one_le_one_div hu_pos hu_mem.2.le) (hI₀ ▸ hanti) fun x y hx hy hxy ↦ by
      simpa [div_one] using hlip x y (hI₀ ▸ hx) (hI₀ ▸ hy) hxy
  have hτ_eq : (1 / (1 / u)) * ((1 - γ) / (2 * γ)) = τ := by
    dsimp [τ, r]
    field_simp [hu_pos.ne', h0.ne']
  rw [hI₀, hτ_eq] at hT_raw
  have ht_gt : r < τ / (1 + τ) := by
    have hden_pos : 0 < γ + u * r := by positivity
    have hden_lt : γ + u * r < u := by
      have : u - (γ + u * r) = r ^ 2 := by dsimp [u, r]; ring
      nlinarith [sq_pos_of_pos hr_pos]
    have h1τ : 1 + τ = (γ + u * r) / γ := by
      dsimp [τ]
      field_simp [h0.ne']
    have hdiv : τ / (1 + τ) = u * r / (γ + u * r) := by
      rw [h1τ]
      dsimp [τ]
      field_simp [h0.ne', hden_pos.ne']
    rw [hdiv, lt_div_iff₀ hden_pos]
    nlinarith
  have hr_lt_span : r < sSup F - sInf F := by
    rw [hsup, hinf, sub_zero]
    have hu_eq : 1 - u = r := by dsimp [u, r]; ring
    have hlt_exp : u < Real.exp (-r) := by
      have hgt1 : 1 - r < Real.exp (-r) := by
        have h := Real.add_one_lt_exp (show (-r : ℝ) ≠ 0 by linarith)
        linarith
      linarith
    have hlog_lt : Real.log u < -r := by
      rw [← Real.log_exp (-r)]
      exact Real.log_lt_log hu_pos hlt_exp
    linarith
  have hspan_lt_1 : sSup F - sInf F < 1 := by
    rw [hsup, hinf, sub_zero]
    have hexp_gt : Real.exp (-1) < (1 / 2 : ℝ) := by
      rw [Real.exp_neg, one_div]
      have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact inv_lt_inv₀ (by linarith) zero_lt_two |>.mpr he2
    have hlog_gt : -1 < Real.log u := by
      have := Real.log_lt_log (Real.exp_pos (-1)) (hexp_gt.trans hu_mem.1)
      rwa [Real.log_exp] at this
    linarith
  exact ⟨hF_comp, hF_ne, hτ_pos, hT_raw, hinf, hsup, ht_gt, hr_lt_span, hspan_lt_1⟩

private lemma heteroProd_subset_cover {m₁ m₂ : ℕ} {α : Fin m₁ → ℝ} {β : Fin m₂ → ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Ioo 0 1) (hβ_mem : ∀ j, β j ∈ Set.Ioo 0 1)
    (hα_sum : 1 < ∑ i : Fin m₁, (1 - α i) / 2)
    (hβ_sum : 1 < ∑ j : Fin m₂, (1 - β j) / 2) :
    Set.Icc
        ((∏ i : Fin m₁, (1 + α i) / 2) * (∏ j : Fin m₂, (1 + β j) / 2))
        1 ⊆
      heteroProdGamma α β := by
  let γ : Fin (m₁ + m₂) → ℝ := Fin.append α β
  have hγ_mem : ∀ k : Fin (m₁ + m₂), γ k ∈ Set.Ioo 0 1 := by
    intro k
    rcases lt_or_ge k.val m₁ with hlt | hge
    · let i : Fin m₁ := ⟨k.val, hlt⟩
      have hk : k = Fin.castAdd m₂ i := Fin.ext rfl
      rw [hk, show γ (Fin.castAdd m₂ i) = α i from Fin.append_left α β i]
      exact hα_mem i
    · let j : Fin m₂ := ⟨k.val - m₁, by omega⟩
      have hk : k = Fin.natAdd m₁ j := Fin.ext (by simp [j]; omega)
      rw [hk, show γ (Fin.natAdd m₁ j) = β j from Fin.append_right α β j]
      exact hβ_mem j
  let F : Fin (m₁ + m₂) → Set ℝ := fun k ↦
    (fun x : ℝ ↦ -Real.log x) '' (centralCantorSet (γ k) ∩ Set.Icc ((1 + γ k) / 2) 1)
  let τ : Fin (m₁ + m₂) → ℝ := fun k ↦
    ((1 + γ k) / 2) * ((1 - γ k) / 2) / γ k
  have hcomp : ∀ k, IsCompact (F k) := fun k ↦
    (heteroProd_component_facts (hγ_mem k).1 (hγ_mem k).2).1
  have hne : ∀ k, (F k).Nonempty := fun k ↦
    (heteroProd_component_facts (hγ_mem k).1 (hγ_mem k).2).2.1
  have hτ : ∀ k, 0 < τ k := fun k ↦
    (heteroProd_component_facts (hγ_mem k).1 (hγ_mem k).2).2.2.1
  have hT : ∀ k, HasThickness (F k) (τ k) := fun k ↦
    (heteroProd_component_facts (hγ_mem k).1 (hγ_mem k).2).2.2.2.1
  have hinf : ∀ k, sInf (F k) = 0 := fun k ↦
    (heteroProd_component_facts (hγ_mem k).1 (hγ_mem k).2).2.2.2.2.1
  have hsup : ∀ k, sSup (F k) = -Real.log ((1 + γ k) / 2) := fun k ↦
    (heteroProd_component_facts (hγ_mem k).1 (hγ_mem k).2).2.2.2.2.2.1
  have ht_gt : ∀ k, (1 - γ k) / 2 < τ k / (1 + τ k) := fun k ↦
    (heteroProd_component_facts (hγ_mem k).1 (hγ_mem k).2).2.2.2.2.2.2.1
  have hr_lt_span : ∀ k, (1 - γ k) / 2 < sSup (F k) - sInf (F k) := fun k ↦
    (heteroProd_component_facts (hγ_mem k).1 (hγ_mem k).2).2.2.2.2.2.2.2.1
  have hspan_lt_1 : ∀ k, sSup (F k) - sInf (F k) < 1 := fun k ↦
    (heteroProd_component_facts (hγ_mem k).1 (hγ_mem k).2).2.2.2.2.2.2.2.2
  have hgap_cov : ∀ (k₀ : Fin (m₁ + m₂)) (u v : ℝ), IsBoundedGap (F k₀) u v →
      v - u ≤ ∑ k ∈ Finset.univ.erase k₀,
        min (sSup (F k) - sInf (F k)) ((τ k / (1 + τ k)) * ((1 + τ k₀) * (v - u))) := by
    intro k₀ u v huv
    rw [isBoundedGap_iff] at huv
    have huv_pos : 0 < v - u := sub_pos.mpr huv.1
    have huv_le1 : v - u < 1 :=
      (sub_le_sub (le_csSup (hcomp k₀).bddAbove huv.2.2.1)
        (csInf_le (hcomp k₀).bddBelow huv.2.1)).trans_lt (hspan_lt_1 k₀)
    have hterm_ge : ∀ k : Fin (m₁ + m₂),
        ((1 - γ k) / 2) * (v - u) ≤
          min (sSup (F k) - sInf (F k)) ((τ k / (1 + τ k)) * ((1 + τ k₀) * (v - u))) := by
      intro k
      refine le_min ?_ ?_
      · calc ((1 - γ k) / 2) * (v - u) ≤ ((1 - γ k) / 2) * 1 :=
              mul_le_mul_of_nonneg_left huv_le1.le (by have := (hγ_mem k).2; linarith)
          _ = (1 - γ k) / 2 := mul_one _
          _ ≤ sSup (F k) - sInf (F k) := (hr_lt_span k).le
      · have h1τ : (1 : ℝ) ≤ 1 + τ k₀ := by linarith [hτ k₀]
        have ht_le : (1 - γ k) / 2 ≤ (τ k / (1 + τ k)) * (1 + τ k₀) :=
          (ht_gt k).le.trans (le_mul_of_one_le_right
            (div_nonneg (hτ k).le (by linarith [hτ k])) h1τ)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ht_le huv_pos.le
    let w : Fin (m₁ + m₂) → ℝ := fun k ↦
      min (sSup (F k) - sInf (F k)) ((τ k / (1 + τ k)) * ((1 + τ k₀) * (v - u)))
    have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ le_min
      (sub_nonneg.mpr (csInf_le_csSup (hne k) (hcomp k).bddBelow (hcomp k).bddAbove))
      (by have := hτ k; have := hτ k₀; positivity)
    change v - u ≤ ∑ k ∈ Finset.univ.erase k₀, w k
    rcases lt_or_ge k₀.val m₁ with hk₀_lt | hk₀_ge
    · let S_β : Finset (Fin (m₁ + m₂)) := Finset.univ.image (Fin.natAdd m₁)
      have hS_sub : S_β ⊆ Finset.univ.erase k₀ := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨j, _, rfl⟩ := hk
        exact Finset.mem_erase.mpr ⟨fun heq ↦ by
          have hv := congrArg Fin.val heq
          simp only [Fin.val_natAdd] at hv
          omega, Finset.mem_univ _⟩
      have hsum_β : ∑ k ∈ S_β, w k = ∑ j : Fin m₂, w (Fin.natAdd m₁ j) := by
        rw [Finset.sum_image]
        intro a _ b _ heq
        exact Fin.ext (by have hv := congrArg Fin.val heq; simpa [Fin.val_natAdd] using hv)
      calc v - u ≤ (∑ j : Fin m₂, (1 - β j) / 2) * (v - u) :=
            le_mul_of_one_le_left huv_pos.le hβ_sum.le
        _ = ∑ j : Fin m₂, ((1 - β j) / 2) * (v - u) := Finset.sum_mul _ _ _
        _ ≤ ∑ j : Fin m₂, w (Fin.natAdd m₁ j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hγ_eq : γ (Fin.natAdd m₁ j) = β j := Fin.append_right α β j
            simpa [w, hγ_eq] using hterm_ge (Fin.natAdd m₁ j)
        _ = ∑ k ∈ S_β, w k := hsum_β.symm
        _ ≤ ∑ k ∈ Finset.univ.erase k₀, w k :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ ↦ hw_nn k
    · let S_α : Finset (Fin (m₁ + m₂)) := Finset.univ.image (Fin.castAdd m₂)
      have hS_sub : S_α ⊆ Finset.univ.erase k₀ := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨i, _, rfl⟩ := hk
        exact Finset.mem_erase.mpr ⟨fun heq ↦ by
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castAdd] at hv
          omega, Finset.mem_univ _⟩
      have hsum_α : ∑ k ∈ S_α, w k = ∑ i : Fin m₁, w (Fin.castAdd m₂ i) := by
        rw [Finset.sum_image]
        intro a _ b _ heq
        exact Fin.ext (by have hv := congrArg Fin.val heq; simpa [Fin.val_castAdd] using hv)
      calc v - u ≤ (∑ i : Fin m₁, (1 - α i) / 2) * (v - u) :=
            le_mul_of_one_le_left huv_pos.le hα_sum.le
        _ = ∑ i : Fin m₁, ((1 - α i) / 2) * (v - u) := Finset.sum_mul _ _ _
        _ ≤ ∑ i : Fin m₁, w (Fin.castAdd m₂ i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hγ_eq : γ (Fin.castAdd m₂ i) = α i := Fin.append_left α β i
            simpa [w, hγ_eq] using hterm_ge (Fin.castAdd m₂ i)
        _ = ∑ k ∈ S_α, w k := hsum_α.symm
        _ ≤ ∑ k ∈ Finset.univ.erase k₀, w k :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ ↦ hw_nn k
  have hsum := sumset_eq_Icc_of_hasThickness F τ hcomp hne hτ hT hgap_cov
  have hinf_sum : ∑ k : Fin (m₁ + m₂), sInf (F k) = 0 := by simp [hinf]
  have hsup_sum : ∑ k : Fin (m₁ + m₂), sSup (F k) =
      -Real.log ((∏ i : Fin m₁, (1 + α i) / 2) * (∏ j : Fin m₂, (1 + β j) / 2)) := by
    have hprod_pos1 : 0 < ∏ i : Fin m₁, (1 + α i) / 2 :=
      Finset.prod_pos fun i _ ↦ by have := (hα_mem i).1; linarith
    have hprod_pos2 : 0 < ∏ j : Fin m₂, (1 + β j) / 2 :=
      Finset.prod_pos fun j _ ↦ by have := (hβ_mem j).1; linarith
    rw [Real.log_mul hprod_pos1.ne' hprod_pos2.ne',
      real_log_finset_prod Finset.univ (fun i _ ↦ by have := (hα_mem i).1; linarith),
      real_log_finset_prod Finset.univ (fun j _ ↦ by have := (hβ_mem j).1; linarith)]
    simp_rw [hsup]
    rw [Fin.sum_univ_add, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show γ (Fin.castAdd m₂ i) = α i from Fin.append_left α β i]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show γ (Fin.natAdd m₁ j) = β j from Fin.append_right α β j]
  have hP_pos : 0 < (∏ i : Fin m₁, (1 + α i) / 2) * (∏ j : Fin m₂, (1 + β j) / 2) :=
    mul_pos (Finset.prod_pos fun i _ ↦ by have := (hα_mem i).1; linarith)
      (Finset.prod_pos fun j _ ↦ by have := (hβ_mem j).1; linarith)
  intro z hz
  have hz_pos : 0 < z := hP_pos.trans_le hz.1
  have hlog_mem : -Real.log z ∈ Set.Icc (∑ k, sInf (F k)) (∑ k, sSup (F k)) := by
    rw [hinf_sum, hsup_sum]
    refine ⟨neg_nonneg.mpr (Real.log_nonpos hz_pos.le hz.2), ?_⟩
    exact neg_le_neg (Real.log_le_log hP_pos hz.1)
  rw [← hsum] at hlog_mem
  obtain ⟨y, hy, hy_sum⟩ := hlog_mem
  choose x hx_mem hx_eq using fun k ↦ hy k (mem_univ k)
  let c : Fin m₁ → ℝ := fun i ↦ x (Fin.castAdd m₂ i)
  let d : Fin m₂ → ℝ := fun j ↦ x (Fin.natAdd m₁ j)
  have hc_pos : ∀ i, 0 < c i := fun i ↦ by
    have hmem := (hx_mem (Fin.castAdd m₂ i)).2
    have hγ_eq : γ (Fin.castAdd m₂ i) = α i := Fin.append_left α β i
    rw [hγ_eq] at hmem
    have := (hα_mem i).1
    linarith [hmem.1]
  have hd_pos : ∀ j, 0 < d j := fun j ↦ by
    have hmem := (hx_mem (Fin.natAdd m₁ j)).2
    have hγ_eq : γ (Fin.natAdd m₁ j) = β j := Fin.append_right α β j
    rw [hγ_eq] at hmem
    have := (hβ_mem j).1
    linarith [hmem.1]
  refine mem_heteroProdGamma_iff.mpr ⟨c, d, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · have hcx := (hx_mem (Fin.castAdd m₂ i)).1
    rwa [show γ (Fin.castAdd m₂ i) = α i from Fin.append_left α β i] at hcx
  · have hdx := (hx_mem (Fin.natAdd m₁ j)).1
    rwa [show γ (Fin.natAdd m₁ j) = β j from Fin.append_right α β j] at hdx
  · have hexp_prod : (∏ i, c i) * (∏ j, d j) =
        Real.exp (∑ i, Real.log (c i) + ∑ j, Real.log (d j)) := by
      rw [Real.exp_add, Real.exp_sum, Real.exp_sum]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (hc_pos i)).symm
      · refine Finset.prod_congr rfl fun j _ ↦ (Real.exp_log (hd_pos j)).symm
    rw [hexp_prod]
    have hlog_eq : ∑ i, Real.log (c i) + ∑ j, Real.log (d j) = Real.log z := by
      have hneg_sum : ∑ k : Fin (m₁ + m₂), (-Real.log (x k)) = -Real.log z := by
        calc ∑ k : Fin (m₁ + m₂), (-Real.log (x k))
            = ∑ k : Fin (m₁ + m₂), y k := Finset.sum_congr rfl fun k _ ↦ hx_eq k
          _ = -Real.log z := hy_sum
      rw [Fin.sum_univ_add] at hneg_sum
      simp only [Finset.sum_neg_distrib] at hneg_sum
      change -∑ i, Real.log (c i) + -∑ j, Real.log (d j) = -Real.log z at hneg_sum
      linarith
    rw [hlog_eq, Real.exp_log hz_pos]

private lemma half_add_le_prodTheta {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    (1 + γ) / 2 ≤ prodTheta γ (prodExponent γ) ∧ prodTheta γ (prodExponent γ) < 1 := by
  have hk := (prodParams_spec h0 h1).1
  have hmem := prodTheta_mem_Ioo h0 h1 hk
  exact ⟨hmem.2, hmem.1.2⟩

private lemma heteroProdChi_pos_le_one {n p : ℕ} {α : Fin n → ℝ} {β : Fin p → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioo 0 1) (hβ : ∀ j, β j ∈ Set.Ioo 0 1) :
    0 < heteroProdChi α β ∧ heteroProdChi α β ≤ 1 := by
  rw [heteroProdChi_def]
  have h1 : 0 < ∏ i, prodTheta (α i) (prodExponent (α i)) :=
    Finset.prod_pos fun i _ ↦ by
      have := (half_add_le_prodTheta (hα i).1 (hα i).2).1
      linarith [(hα i).1]
  have h2 : 0 < ∏ j, prodTheta (β j) (prodExponent (β j)) :=
    Finset.prod_pos fun j _ ↦ by
      have := (half_add_le_prodTheta (hβ j).1 (hβ j).2).1
      linarith [(hβ j).1]
  have h3 : ∏ i, prodTheta (α i) (prodExponent (α i)) ≤ 1 :=
    finset_prod_le_one_of_mem Finset.univ
      (fun i _ ↦ by have := (half_add_le_prodTheta (hα i).1 (hα i).2).1; linarith [(hα i).1])
      (fun i _ ↦ (half_add_le_prodTheta (hα i).1 (hα i).2).2.le)
  have h4 : ∏ j, prodTheta (β j) (prodExponent (β j)) ≤ 1 :=
    finset_prod_le_one_of_mem Finset.univ
      (fun j _ ↦ by have := (half_add_le_prodTheta (hβ j).1 (hβ j).2).1; linarith [(hβ j).1])
      (fun j _ ↦ (half_add_le_prodTheta (hβ j).1 (hβ j).2).2.le)
  exact ⟨mul_pos h1 h2, (mul_le_of_le_one_left h2.le h3).trans h4⟩

/-- **Theorem 6 (first interval)**: given parameter sequences $\alpha \in (0, 1)^n$ and
$\beta \in (0, 1)^p$ with $n > 0$ and the Section 7 $\chi$-weighted tail inequalities
(lines 971–975), `heteroProdIntervalLeft α β` (line 980) is contained in `heteroProdGamma α β`
(generalizing the statement without requiring antitonicity, $\alpha_1 = \beta_1$, or head-sum
bounds). -/
theorem theorem6_heteroProdIntervalLeft_subset {n p : ℕ}
    {α : Fin n → ℝ} {β : Fin p → ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Ioo 0 1) (hβ_mem : ∀ j, β j ∈ Set.Ioo 0 1)
    {n₁ r₁ : ℕ} (hn₀ : 0 < n)
    (hα_tail : heteroProdChi α β *
        (∑ i : Fin n, if n₁ ≤ i.val then (1 - α i) / 2 else 0) > 1)
    (hβ_tail : heteroProdChi α β *
        (∑ j : Fin p, if r₁ ≤ j.val then (1 - β j) / 2 else 0) > 1) :
    heteroProdIntervalLeft α β ⊆ heteroProdGamma α β := by
  obtain ⟨hχ_pos, hχ_le⟩ := heteroProdChi_pos_le_one hα_mem hβ_mem
  have hα_sum : 1 < ∑ i : Fin n, (1 - α i) / 2 := by
    have hsplit : ∑ i : Fin n, (if n₁ ≤ i.val then (1 - α i) / 2 else 0) ≤
        ∑ i : Fin n, (1 - α i) / 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · exact le_rfl
      · have := (hα_mem i).2; linarith
    have hlt_tail : 1 < ∑ i : Fin n, if n₁ ≤ i.val then (1 - α i) / 2 else 0 := by
      by_contra hle
      have hge := not_lt.mp hle
      have : heteroProdChi α β *
          (∑ i : Fin n, if n₁ ≤ i.val then (1 - α i) / 2 else 0) ≤ 1 := by
        calc heteroProdChi α β *
            (∑ i : Fin n, if n₁ ≤ i.val then (1 - α i) / 2 else 0)
            ≤ 1 * 1 := mul_le_mul hχ_le hge (by
              refine Finset.sum_nonneg fun i _ ↦ ?_
              split_ifs <;> [linarith [(hα_mem i).2]; exact le_rfl]) zero_le_one
          _ = 1 := one_mul 1
      linarith
    exact hlt_tail.trans_le hsplit
  have hβ_sum : 1 < ∑ j : Fin p, (1 - β j) / 2 := by
    have hsplit : ∑ j : Fin p, (if r₁ ≤ j.val then (1 - β j) / 2 else 0) ≤
        ∑ j : Fin p, (1 - β j) / 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · exact le_rfl
      · have := (hβ_mem j).2; linarith
    have hlt_tail : 1 < ∑ j : Fin p, if r₁ ≤ j.val then (1 - β j) / 2 else 0 := by
      by_contra hle
      have hge := not_lt.mp hle
      have : heteroProdChi α β *
          (∑ j : Fin p, if r₁ ≤ j.val then (1 - β j) / 2 else 0) ≤ 1 := by
        calc heteroProdChi α β *
            (∑ j : Fin p, if r₁ ≤ j.val then (1 - β j) / 2 else 0)
            ≤ 1 * 1 := mul_le_mul hχ_le hge (by
              refine Finset.sum_nonneg fun j _ ↦ ?_
              split_ifs <;> [linarith [(hβ_mem j).2]; exact le_rfl]) zero_le_one
          _ = 1 := one_mul 1
      linarith
    exact hlt_tail.trans_le hsplit
  have hcov := heteroProd_subset_cover hα_mem hβ_mem hα_sum hβ_sum
  intro z hz
  rw [heteroProdIntervalLeft_def] at hz
  simp only [hn₀, ↓reduceDIte] at hz
  have hu_ge_α : ∀ i, (1 + α i) / 2 ≤ prodTheta (α i) (prodExponent (α i)) := fun i ↦
    (half_add_le_prodTheta (hα_mem i).1 (hα_mem i).2).1
  have hu_ge_β : ∀ j, (1 + β j) / 2 ≤ prodTheta (β j) (prodExponent (β j)) := fun j ↦
    (half_add_le_prodTheta (hβ_mem j).1 (hβ_mem j).2).1
  have hu_pos_α : ∀ i, 0 ≤ (1 + α i) / 2 := fun i ↦ by have := (hα_mem i).1; linarith
  have hu_pos_β : ∀ j, 0 ≤ (1 + β j) / 2 := fun j ↦ by have := (hβ_mem j).1; linarith
  have hθ_le_α : ∀ i, prodTheta (α i) (prodExponent (α i)) ≤ 1 := fun i ↦
    (half_add_le_prodTheta (hα_mem i).1 (hα_mem i).2).2.le
  have hθ_le_β : ∀ j, prodTheta (β j) (prodExponent (β j)) ≤ 1 := fun j ↦
    (half_add_le_prodTheta (hβ_mem j).1 (hβ_mem j).2).2.le
  have ha1_ge : prodTheta (α ⟨0, hn₀⟩) (prodExponent (α ⟨0, hn₀⟩)) ≥
      ∏ i : Fin n, (1 + α i) / 2 := by
    let zeroFin : Fin n := ⟨0, hn₀⟩
    calc ∏ i : Fin n, (1 + α i) / 2
        = ((1 + α zeroFin) / 2) * ∏ i ∈ Finset.univ.erase zeroFin, (1 + α i) / 2 :=
          (Finset.mul_prod_erase Finset.univ (fun i ↦ (1 + α i) / 2)
            (Finset.mem_univ zeroFin)).symm
      _ ≤ ((1 + α zeroFin) / 2) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (hu_pos_α zeroFin)
          exact finset_prod_le_one_of_mem (Finset.univ.erase zeroFin)
            (fun i _ ↦ hu_pos_α i) (fun i _ ↦ by have := (hα_mem i).2; linarith)
      _ = (1 + α zeroFin) / 2 := mul_one _
      _ ≤ prodTheta (α zeroFin) (prodExponent (α zeroFin)) := hu_ge_α zeroFin
  have hβ_prod_ge : ∏ j : Fin p, (1 + β j) / 2 ≤
      ∏ j : Fin p, prodTheta (β j) (prodExponent (β j)) :=
    finset_prod_le_prod_of_mem Finset.univ (fun j _ ↦ hu_pos_β j) (fun j _ ↦ hu_ge_β j)
  have hlower : (∏ i : Fin n, (1 + α i) / 2) * (∏ j : Fin p, (1 + β j) / 2) ≤ z := by
    calc (∏ i : Fin n, (1 + α i) / 2) * (∏ j : Fin p, (1 + β j) / 2)
        = (∏ j : Fin p, (1 + β j) / 2) * (∏ i : Fin n, (1 + α i) / 2) := mul_comm _ _
      _ ≤ (∏ j : Fin p, (1 + β j) / 2) * prodTheta (α ⟨0, hn₀⟩) (prodExponent (α ⟨0, hn₀⟩)) :=
          mul_le_mul_of_nonneg_left ha1_ge (Finset.prod_nonneg fun j _ ↦ hu_pos_β j)
      _ ≤ (∏ j : Fin p, prodTheta (β j) (prodExponent (β j))) *
            prodTheta (α ⟨0, hn₀⟩) (prodExponent (α ⟨0, hn₀⟩)) :=
          mul_le_mul_of_nonneg_right hβ_prod_ge ((hu_pos_α _).trans (hu_ge_α _))
      _ ≤ z := hz.1
  have hupper : z ≤ 1 := hz.2.trans (finset_prod_le_one_of_mem Finset.univ
    (fun j _ ↦ by split_ifs <;> [exact (hu_pos_β j).trans (hu_ge_β j); exact zero_le_one])
    (fun j _ ↦ by split_ifs <;> [exact hθ_le_β j; exact le_rfl]))
  exact hcov ⟨hlower, hupper⟩

/-- **Theorem 6 (second interval)**: symmetrically, `heteroProdIntervalRight α β` (line 984)
is contained in `heteroProdGamma α β`. -/
theorem theorem6_heteroProdIntervalRight_subset {n p : ℕ}
    {α : Fin n → ℝ} {β : Fin p → ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Ioo 0 1) (hβ_mem : ∀ j, β j ∈ Set.Ioo 0 1)
    {n₁ r₁ : ℕ} (hp₀ : 0 < p)
    (hα_tail : heteroProdChi α β *
        (∑ i : Fin n, if n₁ ≤ i.val then (1 - α i) / 2 else 0) > 1)
    (hβ_tail : heteroProdChi α β *
        (∑ j : Fin p, if r₁ ≤ j.val then (1 - β j) / 2 else 0) > 1) :
    heteroProdIntervalRight α β ⊆ heteroProdGamma α β := by
  intro z hz
  rw [heteroProdIntervalRight_def] at hz
  have hχ_comm : heteroProdChi β α = heteroProdChi α β := by
    rw [heteroProdChi_def, heteroProdChi_def, mul_comm]
  have hsub := theorem6_heteroProdIntervalLeft_subset hβ_mem hα_mem
    hp₀ (hχ_comm ▸ hβ_tail) (hχ_comm ▸ hα_tail) hz
  obtain ⟨d, c, hd, hc, hprod⟩ := mem_heteroProdGamma_iff.mp hsub
  exact mem_heteroProdGamma_iff.mpr ⟨c, d, hc, hd, by linarith⟩

private lemma splitProd_embed_A {k j : ℕ} {α : Fin k → ℝ} {β : Fin j → ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Ioo 0 1) (hβ_mem : ∀ t, β t ∈ Set.Ioo 0 1)
    (A : Finset (Fin k))
    (hA_sum : 1 < ∑ i ∈ A, (1 - α i) / 2)
    (hβ_sum : 1 < ∑ t : Fin j, (1 - β t) / 2)
    {z : ℝ}
    (hz : z ∈ Set.Icc
      ((∏ i ∈ A, prodTheta (α i) (prodExponent (α i))) *
        (∏ t : Fin j, prodTheta (β t) (prodExponent (β t)))) 1) :
    z ∈ heteroProdGamma α β := by
  classical
  let e : Fin A.card ≃ {i // i ∈ A} := (A.orderIsoOfFin rfl).toEquiv
  let αA : Fin A.card → ℝ := fun r ↦ α (e r).1
  have hαA_mem : ∀ r, αA r ∈ Set.Ioo 0 1 := fun r ↦ hα_mem (e r).1
  have hαA_sum : 1 < ∑ r : Fin A.card, (1 - αA r) / 2 := by
    have hsum_eq : ∑ r : Fin A.card, (1 - αA r) / 2 = ∑ i ∈ A, (1 - α i) / 2 := by
      rw [← Finset.sum_coe_sort A (fun i ↦ (1 - α i) / 2)]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    linarith
  have hcov := heteroProd_subset_cover hαA_mem hβ_mem hαA_sum hβ_sum
  have hu_ge_α : ∀ i, (1 + α i) / 2 ≤ prodTheta (α i) (prodExponent (α i)) := fun i ↦
    (half_add_le_prodTheta (hα_mem i).1 (hα_mem i).2).1
  have hu_ge_β : ∀ t, (1 + β t) / 2 ≤ prodTheta (β t) (prodExponent (β t)) := fun t ↦
    (half_add_le_prodTheta (hβ_mem t).1 (hβ_mem t).2).1
  have hu_pos_α : ∀ i, 0 ≤ (1 + α i) / 2 := fun i ↦ by have := (hα_mem i).1; linarith
  have hu_pos_β : ∀ t, 0 ≤ (1 + β t) / 2 := fun t ↦ by have := (hβ_mem t).1; linarith
  have hprod_eq1 : (∏ r : Fin A.card, (1 + αA r) / 2) = ∏ i ∈ A, (1 + α i) / 2 := by
    rw [← Finset.prod_coe_sort A (fun i ↦ (1 + α i) / 2)]
    exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
  have hprod_le_A : ∏ i ∈ A, (1 + α i) / 2 ≤
      ∏ i ∈ A, prodTheta (α i) (prodExponent (α i)) :=
    finset_prod_le_prod_of_mem A (fun i _ ↦ hu_pos_α i) (fun i _ ↦ hu_ge_α i)
  have hprod_le_β : ∏ t : Fin j, (1 + β t) / 2 ≤
      ∏ t : Fin j, prodTheta (β t) (prodExponent (β t)) :=
    finset_prod_le_prod_of_mem Finset.univ (fun t _ ↦ hu_pos_β t) (fun t _ ↦ hu_ge_β t)
  have hlower : (∏ r : Fin A.card, (1 + αA r) / 2) * (∏ t : Fin j, (1 + β t) / 2) ≤ z := by
    rw [hprod_eq1]
    exact (mul_le_mul hprod_le_A hprod_le_β
      (Finset.prod_nonneg fun t _ ↦ hu_pos_β t)
      (Finset.prod_nonneg fun i _ ↦ (hu_pos_α i).trans (hu_ge_α i))).trans hz.1
  obtain ⟨cA, d, hcA, hd, hprod⟩ := mem_heteroProdGamma_iff.mp (hcov ⟨hlower, hz.2⟩)
  let c : Fin k → ℝ := fun i ↦ if hi : i ∈ A then cA (e.symm ⟨i, hi⟩) else 1
  refine mem_heteroProdGamma_iff.mpr ⟨c, d, fun i ↦ ?_, hd, ?_⟩
  · dsimp [c]
    split_ifs with hi
    · have hα_eq : αA (e.symm ⟨i, hi⟩) = α i := by
        dsimp [αA]
        simp
      rw [← hα_eq]
      exact hcA _
    · exact one_mem_centralCantorSet (α i)
  · have hprod_c : ∏ i : Fin k, c i = ∏ r : Fin A.card, cA r := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k ↦ i ∈ A) c]
      have h1 : Finset.univ.filter (fun i : Fin k ↦ i ∈ A) = A := by ext; simp
      have hother : ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ∉ A), c i = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hni : i ∉ A := (Finset.mem_filter.mp hi).2
        simp [c, hni]
      rw [h1, hother, mul_one, ← Finset.prod_coe_sort A c]
      symm
      refine Fintype.prod_equiv e cA (fun i : {i // i ∈ A} ↦ c i.1) fun r ↦ ?_
      simp [c, (e r).2]
    rw [hprod_c]
    exact hprod

private lemma splitProd_chi1_le_one {k j : ℕ} {α : Fin k → ℝ} {β : Fin j → ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Ioo 0 1) (hβ_mem : ∀ t, β t ∈ Set.Ioo 0 1)
    (A : Finset (Fin k)) :
    let χ₁ := (∏ i ∈ A, prodTheta (α i) (prodExponent (α i))) *
      (∏ t : Fin j, prodTheta (β t) (prodExponent (β t)))
    0 < χ₁ ∧ χ₁ ≤ 1 := by
  intro χ₁
  have h1 : 0 < ∏ i ∈ A, prodTheta (α i) (prodExponent (α i)) :=
    Finset.prod_pos fun i _ ↦ by
      have := (half_add_le_prodTheta (hα_mem i).1 (hα_mem i).2).1
      linarith [(hα_mem i).1]
  have h2 : 0 < ∏ t : Fin j, prodTheta (β t) (prodExponent (β t)) :=
    Finset.prod_pos fun t _ ↦ by
      have := (half_add_le_prodTheta (hβ_mem t).1 (hβ_mem t).2).1
      linarith [(hβ_mem t).1]
  have h3 : ∏ i ∈ A, prodTheta (α i) (prodExponent (α i)) ≤ 1 :=
    finset_prod_le_one_of_mem A
      (fun i _ ↦ by
        have := (half_add_le_prodTheta (hα_mem i).1 (hα_mem i).2).1; linarith [(hα_mem i).1])
      (fun i _ ↦ (half_add_le_prodTheta (hα_mem i).1 (hα_mem i).2).2.le)
  have h4 : ∏ t : Fin j, prodTheta (β t) (prodExponent (β t)) ≤ 1 :=
    finset_prod_le_one_of_mem Finset.univ
      (fun t _ ↦ by
        have := (half_add_le_prodTheta (hβ_mem t).1 (hβ_mem t).2).1; linarith [(hβ_mem t).1])
      (fun t _ ↦ (half_add_le_prodTheta (hβ_mem t).1 (hβ_mem t).2).2.le)
  exact ⟨mul_pos h1 h2, (mul_le_of_le_one_left h2.le h3).trans h4⟩

/-- **Section 7 (interval $I_1$, lines 1057)**: under the splitting tail constraints (82),
$I_1 \subseteq \Gamma(\alpha, \beta)$ (generalizing the statement without requiring antitonicity,
disjointness, or head-sum bounds). -/
theorem section7_splitProd_I1_subset {k j : ℕ} {α : Fin k → ℝ} {β : Fin j → ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Ioo 0 1) (hβ_mem : ∀ t, β t ∈ Set.Ioo 0 1)
    (hj₀ : 0 < j) (A A₁ A₂ : Finset (Fin k))
    (hA_union : A₁ ∪ A₂ = A)
    {n₁ : ℕ}
    (χ₁ : ℝ)
    (hχ₁_def : χ₁ = (∏ i ∈ A, prodTheta (α i) (prodExponent (α i))) *
      (∏ t : Fin j, prodTheta (β t) (prodExponent (β t))))
    (hA₂_tail : χ₁ * (∑ i ∈ A₂, (1 - α i) / 2) > 1)
    (hβ_tail : χ₁ * (∑ t : Fin j, if n₁ ≤ t.val then (1 - β t) / 2 else 0) > 1) :
    splitProdI1 α β A ⊆ heteroProdGamma α β := by
  subst hχ₁_def
  obtain ⟨_, hχ_le⟩ := splitProd_chi1_le_one hα_mem hβ_mem A
  have hA₂_sub : A₂ ⊆ A := hA_union ▸ Finset.subset_union_right
  have hA_sum : 1 < ∑ i ∈ A, (1 - α i) / 2 := by
    have h1 : 1 < ∑ i ∈ A₂, (1 - α i) / 2 := by
      by_contra hle
      have hge := not_lt.mp hle
      have hnn : 0 ≤ ∑ i ∈ A₂, (1 - α i) / 2 :=
        Finset.sum_nonneg fun i _ ↦ by linarith [(hα_mem i).2]
      have hmul := mul_le_mul hχ_le hge hnn zero_le_one
      linarith
    exact h1.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hA₂_sub
      fun i _ _ ↦ by linarith [(hα_mem i).2])
  have hβ_sum : 1 < ∑ t : Fin j, (1 - β t) / 2 := by
    have h1 : 1 < ∑ t : Fin j, if n₁ ≤ t.val then (1 - β t) / 2 else 0 := by
      by_contra hle
      have hge := not_lt.mp hle
      have hnn : 0 ≤ ∑ t : Fin j, if n₁ ≤ t.val then (1 - β t) / 2 else 0 :=
        Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [linarith [(hβ_mem t).2]; exact le_rfl]
      have hmul := mul_le_mul hχ_le hge hnn zero_le_one
      linarith
    exact h1.trans_le (Finset.sum_le_sum fun t _ ↦ by
      split_ifs <;> [exact le_rfl; linarith [(hβ_mem t).2]])
  intro z hz
  rw [splitProdI1_def] at hz
  simp only [hj₀, ↓reduceDIte] at hz
  have hθ_nn_β : ∀ t, 0 ≤ prodTheta (β t) (prodExponent (β t)) := fun t ↦ by
    have := (half_add_le_prodTheta (hβ_mem t).1 (hβ_mem t).2).1
    linarith [(hβ_mem t).1]
  have hθ_le1_β : ∀ t, prodTheta (β t) (prodExponent (β t)) ≤ 1 := fun t ↦
    (half_add_le_prodTheta (hβ_mem t).1 (hβ_mem t).2).2.le
  have hθ_nn_α : ∀ i, 0 ≤ prodTheta (α i) (prodExponent (α i)) := fun i ↦ by
    have := (half_add_le_prodTheta (hα_mem i).1 (hα_mem i).2).1
    linarith [(hα_mem i).1]
  have hθ_le1_α : ∀ i, prodTheta (α i) (prodExponent (α i)) ≤ 1 := fun i ↦
    (half_add_le_prodTheta (hα_mem i).1 (hα_mem i).2).2.le
  have hprod_le_b1 : ∏ t : Fin j, prodTheta (β t) (prodExponent (β t)) ≤
      prodTheta (β ⟨0, hj₀⟩) (prodExponent (β ⟨0, hj₀⟩)) := by
    let zeroFin : Fin j := ⟨0, hj₀⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ prodTheta (β t) (prodExponent (β t)))
      (Finset.mem_univ zeroFin)]
    exact mul_le_of_le_one_right (hθ_nn_β zeroFin)
      (finset_prod_le_one_of_mem (Finset.univ.erase zeroFin)
        (fun t _ ↦ hθ_nn_β t) (fun t _ ↦ hθ_le1_β t))
  have hprodA_nn : 0 ≤ ∏ i ∈ A, prodTheta (α i) (prodExponent (α i)) :=
    Finset.prod_nonneg fun i _ ↦ hθ_nn_α i
  have hprodA_le1 : ∏ i ∈ A, prodTheta (α i) (prodExponent (α i)) ≤ 1 :=
    finset_prod_le_one_of_mem A (fun i _ ↦ hθ_nn_α i) (fun i _ ↦ hθ_le1_α i)
  refine splitProd_embed_A hα_mem hβ_mem A hA_sum hβ_sum ⟨?_, hz.2.trans hprodA_le1⟩
  exact (mul_le_mul_of_nonneg_left hprod_le_b1 hprodA_nn).trans hz.1

/-- **Section 7 (interval $I_2$, lines 1061)**: under the splitting tail constraints (82),
$I_2 \subseteq \Gamma(\alpha, \beta)$ (generalizing the statement without requiring antitonicity,
disjointness, or head-sum bounds). -/
theorem section7_splitProd_I2_subset {k j : ℕ} {α : Fin k → ℝ} {β : Fin j → ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Ioo 0 1) (hβ_mem : ∀ t, β t ∈ Set.Ioo 0 1)
    (A A₁ A₂ : Finset (Fin k))
    (hA_union : A₁ ∪ A₂ = A)
    {n₁ : ℕ}
    (χ₁ : ℝ)
    (hχ₁_def : χ₁ = (∏ i ∈ A, prodTheta (α i) (prodExponent (α i))) *
      (∏ t : Fin j, prodTheta (β t) (prodExponent (β t))))
    (hA₂_tail : χ₁ * (∑ i ∈ A₂, (1 - α i) / 2) > 1)
    (hβ_tail : χ₁ * (∑ t : Fin j, if n₁ ≤ t.val then (1 - β t) / 2 else 0) > 1) :
    splitProdI2 β ⊆ heteroProdGamma α β := by
  subst hχ₁_def
  obtain ⟨_, hχ_le⟩ := splitProd_chi1_le_one hα_mem hβ_mem A
  have hA₂_sub : A₂ ⊆ A := hA_union ▸ Finset.subset_union_right
  have hA_sum : 1 < ∑ i ∈ A, (1 - α i) / 2 := by
    have h1 : 1 < ∑ i ∈ A₂, (1 - α i) / 2 := by
      by_contra hle
      have hge := not_lt.mp hle
      have hnn : 0 ≤ ∑ i ∈ A₂, (1 - α i) / 2 :=
        Finset.sum_nonneg fun i _ ↦ by linarith [(hα_mem i).2]
      have hmul := mul_le_mul hχ_le hge hnn zero_le_one
      linarith
    exact h1.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hA₂_sub
      fun i _ _ ↦ by linarith [(hα_mem i).2])
  have hβ_sum : 1 < ∑ t : Fin j, (1 - β t) / 2 := by
    have h1 : 1 < ∑ t : Fin j, if n₁ ≤ t.val then (1 - β t) / 2 else 0 := by
      by_contra hle
      have hge := not_lt.mp hle
      have hnn : 0 ≤ ∑ t : Fin j, if n₁ ≤ t.val then (1 - β t) / 2 else 0 :=
        Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [linarith [(hβ_mem t).2]; exact le_rfl]
      have hmul := mul_le_mul hχ_le hge hnn zero_le_one
      linarith
    exact h1.trans_le (Finset.sum_le_sum fun t _ ↦ by
      split_ifs <;> [exact le_rfl; linarith [(hβ_mem t).2]])
  intro z hz
  rw [splitProdI2_def] at hz
  have hθ_nn_β : ∀ t, 0 ≤ prodTheta (β t) (prodExponent (β t)) := fun t ↦ by
    have := (half_add_le_prodTheta (hβ_mem t).1 (hβ_mem t).2).1
    linarith [(hβ_mem t).1]
  have hθ_le1_β : ∀ t, prodTheta (β t) (prodExponent (β t)) ≤ 1 := fun t ↦
    (half_add_le_prodTheta (hβ_mem t).1 (hβ_mem t).2).2.le
  have hθ_nn_α : ∀ i, 0 ≤ prodTheta (α i) (prodExponent (α i)) := fun i ↦ by
    have := (half_add_le_prodTheta (hα_mem i).1 (hα_mem i).2).1
    linarith [(hα_mem i).1]
  have hθ_le1_α : ∀ i, prodTheta (α i) (prodExponent (α i)) ≤ 1 := fun i ↦
    (half_add_le_prodTheta (hα_mem i).1 (hα_mem i).2).2.le
  have hprodA_le1 : ∏ i ∈ A, prodTheta (α i) (prodExponent (α i)) ≤ 1 :=
    finset_prod_le_one_of_mem A (fun i _ ↦ hθ_nn_α i) (fun i _ ↦ hθ_le1_α i)
  have hprod_β_nn : 0 ≤ ∏ t : Fin j, prodTheta (β t) (prodExponent (β t)) :=
    Finset.prod_nonneg fun t _ ↦ hθ_nn_β t
  have hupper : z ≤ 1 := hz.2.trans (finset_prod_le_one_of_mem Finset.univ
    (fun t _ ↦ by split_ifs <;> [exact hθ_nn_β t; exact zero_le_one])
    (fun t _ ↦ by split_ifs <;> [exact hθ_le1_β t; exact le_rfl]))
  refine splitProd_embed_A hα_mem hβ_mem A hA_sum hβ_sum ⟨?_, hupper⟩
  calc (∏ i ∈ A, prodTheta (α i) (prodExponent (α i))) *
        (∏ t : Fin j, prodTheta (β t) (prodExponent (β t)))
      ≤ 1 * (∏ t : Fin j, prodTheta (β t) (prodExponent (β t))) :=
        mul_le_mul_of_nonneg_right hprodA_le1 hprod_β_nn
    _ = ∏ t : Fin j, prodTheta (β t) (prodExponent (β t)) := one_mul _
    _ ≤ z := hz.1

/-- **Section 7 (interval $I_3$, lines 1066)**: symmetrically, under the splitting tail constraints
(84), $I_3 \subseteq \Gamma(\alpha, \beta)$. -/
theorem section7_splitProd_I3_subset {k j : ℕ} {α : Fin k → ℝ} {β : Fin j → ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Ioo 0 1) (hβ_mem : ∀ t, β t ∈ Set.Ioo 0 1)
    (hk₀ : 0 < k) (B B₁ B₂ : Finset (Fin j))
    (hB_union : B₁ ∪ B₂ = B)
    {m₁ : ℕ}
    (χ₂ : ℝ)
    (hχ₂_def : χ₂ = (∏ i ∈ B, prodTheta (β i) (prodExponent (β i))) *
      (∏ t : Fin k, prodTheta (α t) (prodExponent (α t))))
    (hB₂_tail : χ₂ * (∑ i ∈ B₂, (1 - β i) / 2) > 1)
    (hα_tail : χ₂ * (∑ t : Fin k, if m₁ ≤ t.val then (1 - α t) / 2 else 0) > 1) :
    splitProdI3 α β B ⊆ heteroProdGamma α β := by
  intro z hz
  rw [splitProdI3_def] at hz
  have hsub := section7_splitProd_I1_subset hβ_mem hα_mem hk₀ B B₁ B₂
    hB_union χ₂ hχ₂_def hB₂_tail hα_tail hz
  obtain ⟨d, c, hd, hc, hprod⟩ := mem_heteroProdGamma_iff.mp hsub
  exact mem_heteroProdGamma_iff.mpr ⟨c, d, hc, hd, by linarith⟩

/-- **Section 7 (interval $I_4$, lines 1070)**: symmetrically, under the splitting tail constraints
(84), $I_4 \subseteq \Gamma(\alpha, \beta)$. -/
theorem section7_splitProd_I4_subset {k j : ℕ} {α : Fin k → ℝ} {β : Fin j → ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Ioo 0 1) (hβ_mem : ∀ t, β t ∈ Set.Ioo 0 1)
    (B B₁ B₂ : Finset (Fin j))
    (hB_union : B₁ ∪ B₂ = B)
    {m₁ : ℕ}
    (χ₂ : ℝ)
    (hχ₂_def : χ₂ = (∏ i ∈ B, prodTheta (β i) (prodExponent (β i))) *
      (∏ t : Fin k, prodTheta (α t) (prodExponent (α t))))
    (hB₂_tail : χ₂ * (∑ i ∈ B₂, (1 - β i) / 2) > 1)
    (hα_tail : χ₂ * (∑ t : Fin k, if m₁ ≤ t.val then (1 - α t) / 2 else 0) > 1) :
    splitProdI4 α ⊆ heteroProdGamma α β := by
  intro z hz
  rw [splitProdI4_def] at hz
  have hsub := section7_splitProd_I2_subset hβ_mem hα_mem B B₁ B₂
    hB_union χ₂ hχ₂_def hB₂_tail hα_tail hz
  obtain ⟨d, c, hd, hc, hprod⟩ := mem_heteroProdGamma_iff.mp hsub
  exact mem_heteroProdGamma_iff.mpr ⟨c, d, hc, hd, by linarith⟩

end HeterogeneousAndSplitProducts

end Papers.arxiv_2307_08135
